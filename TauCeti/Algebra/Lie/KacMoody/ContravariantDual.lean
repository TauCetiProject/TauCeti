/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.AntiInvolution
public import TauCeti.Algebra.Lie.KacMoody.ISupWeightSpace
public import TauCeti.LinearAlgebra.Projection
import TauCeti.Algebra.Lie.Dual.Transpose
import TauCeti.Algebra.Lie.Faithful
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Contravariant duals of Kac–Moody modules

The contravariant action on a functional is `⁅x, f⁆ m = -f ⁅ω x, m⁆`, where `ω` is the
Chevalley involution. Thus Cartan elements act by transpose, and raising and lowering generators
are transposes of each other. Unlike the ordinary contragredient action, this action preserves
weights. It is the action used to interpret contravariant forms as module homomorphisms.
Formally it is Mathlib's contragredient Lie module `Module.Dual K M`, pulled back along Tau
Ceti's `chevalleyInvolution` with Mathlib's `LieRingModule.compLieHom` and
`LieModule.compLieHom`; transposition likewise pulls back `LieModuleHom.dualMap`.

`ContravariantDual` is the full algebraic dual with this action. Its restricted dual
`contravariantRestrictedDual` is the sum of its weight spaces (see `iSupWeightSpace`).
For a weight module, restriction identifies the `μ`-weight space with `(M_μ)*`. In particular,
a functional of weight `μ` vanishes on every weight space other than `μ`.
The restricted dual is stable under the action, and module homomorphisms act on it by transpose.
The equivalence `contravariantRestrictedDualEquivDirectSum` identifies its carrier with
`⨁ μ, (M_μ)*`; it is itself a weight module. No finite-dimensionality of the original module
is required.

A bilinear form `B` on `M` is contravariant when `B ⁅x, m⁆ n = -B m ⁅ω x, n⁆`, that is, when
`m ↦ B m` is a homomorphism from `M` to its contravariant dual. For such a form Cartan elements
are self-adjoint and `eᵢ`, `fᵢ` are adjoint to each other, the adjoint of an element `u` of the
enveloping algebra is `chevalleyAntiInvolution R u`
(`apply_representation_of_contravariant`), and weight spaces of distinct weights are orthogonal
(`apply_eq_zero_of_mem_weightSpace_of_ne`).

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §9.4.
-/

public section

open scoped DirectSum

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
  (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
  [LieModule K (PresentedLieAlgebra R) M]

/-- The full algebraic dual, with its action twisted by the Chevalley involution.
The restricted dual is the sum of weight spaces of this module. -/
-- Expose the type synonym so the transported additive and scalar structures compute.
@[expose]
def ContravariantDual (_R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
    (M : Type*) [AddCommGroup M] [Module K M] := Module.Dual K M

namespace ContravariantDual

instance : AddCommGroup (ContravariantDual R M) :=
  inferInstanceAs (AddCommGroup (Module.Dual K M))

instance : Module K (ContravariantDual R M) :=
  inferInstanceAs (Module K (Module.Dual K M))

/-- The underlying linear equivalence with the full algebraic dual; it does not preserve the
ordinary contragredient action. -/
def toDual : ContravariantDual R M ≃ₗ[K] Module.Dual K M := LinearEquiv.refl K _

noncomputable instance : LieRingModule (PresentedLieAlgebra R) (ContravariantDual R M) :=
  LieRingModule.compLieHom (Module.Dual K M) (chevalleyInvolution R).toLieHom

noncomputable instance : LieModule K (PresentedLieAlgebra R) (ContravariantDual R M) :=
  LieModule.compLieHom (Module.Dual K M) (chevalleyInvolution R).toLieHom

/-- Evaluation of the twisted dual action. -/
@[simp]
theorem toDual_lie (x : PresentedLieAlgebra R) (f : ContravariantDual R M) (m : M) :
    toDual R M ⁅x, f⁆ m = -toDual R M f ⁅chevalleyInvolution R x, m⁆ := (rfl)

omit [LieRingModule (PresentedLieAlgebra R) M] [LieModule K (PresentedLieAlgebra R) M] in
variable {R M} in
/-- Elements of the contravariant dual are determined by their values as functionals. -/
@[ext]
theorem ext {f g : ContravariantDual R M} (h : ∀ m, toDual R M f m = toDual R M g m) :
    f = g :=
  (toDual R M).injective (LinearMap.ext h)

/-- A dual weight vector is a functional intertwining all Cartan actions with its weight. -/
theorem mem_weightSpace_iff (μ : Module.Dual K H) (f : ContravariantDual R M) :
    f ∈ weightSpace R (ContravariantDual R M) μ ↔
      ∀ h m, toDual R M f ⁅cartanElement R h, m⁆ = μ h * toDual R M f m := by
  rw [KacMoody.mem_weightSpace_iff]
  constructor
  · intro hf h m
    have := congrArg (fun g => toDual R M g m) (hf h)
    simpa using this
  · intro hf h
    ext m
    simpa using hf h m

variable {R M}

/-- A dual weight vector pairs trivially with vectors of a different weight. -/
theorem apply_eq_zero_of_ne {μ ν : Module.Dual K H} {f : ContravariantDual R M}
    (hf : f ∈ weightSpace R (ContravariantDual R M) μ) {m : M}
    (hm : m ∈ weightSpace R M ν) (hne : μ ≠ ν) : toDual R M f m = 0 := by
  obtain ⟨h, hh⟩ := DFunLike.ne_iff.mp hne
  have heq := (mem_weightSpace_iff R M μ f).mp hf h m
  rw [KacMoody.mem_weightSpace_iff.mp hm h, map_smul, smul_eq_mul] at heq
  exact (mul_eq_mul_right_iff.mp heq).resolve_left hh.symm

variable (R M)

/-- On a weight module, dual weight vectors are exactly the functionals supported at one weight.
This characterizes the summands of the restricted dual inside the full dual. -/
theorem mem_weightSpace_iff_forall_apply_eq_zero
    (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H) (f : ContravariantDual R M) :
    f ∈ weightSpace R (ContravariantDual R M) μ ↔
      ∀ ν, ν ≠ μ → ∀ m ∈ weightSpace R M ν, toDual R M f m = 0 := by
  refine ⟨fun hf ν hν m hm => apply_eq_zero_of_ne hf hm (Ne.symm hν), fun hf => ?_⟩
  rw [mem_weightSpace_iff]
  intro h
  refine LinearMap.congr_fun (Submodule.hom_ext_of_iSup_eq_top hM
    (f := (toDual R M f).comp (LieModule.toEnd K (PresentedLieAlgebra R) M (cartanElement R h)))
    (g := μ h • toDual R M f) fun ν m hm => ?_)
  simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply,
    KacMoody.mem_weightSpace_iff.mp hm h, map_smul, smul_eq_mul]
  by_cases hν : ν = μ
  · rw [hν]
  · rw [hf ν hν m hm, mul_zero, mul_zero]

/-- Restriction of a dual weight vector to the corresponding weight space. -/
noncomputable def weightSpaceToDual (μ : Module.Dual K H) :
    weightSpace R (ContravariantDual R M) μ →ₗ[K] Module.Dual K (weightSpace R M μ) :=
  (weightSpace R M μ).dualRestrict.comp
    ((toDual R M).toLinearMap.comp (weightSpace R (ContravariantDual R M) μ).subtype)

@[simp]
theorem weightSpaceToDual_apply (μ : Module.Dual K H)
    (f : weightSpace R (ContravariantDual R M) μ) (m : weightSpace R M μ) :
    weightSpaceToDual R M μ f m = toDual R M f m := (rfl)

/-- On a weight module, restricting a dual weight vector to its weight space loses no
information. -/
theorem weightSpaceToDual_injective (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H) :
    Function.Injective (weightSpaceToDual R M μ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  ext m
  refine LinearMap.congr_fun (Submodule.hom_ext_of_iSup_eq_top hM (f := toDual R M f) (g := 0)
    fun ν m hm => ?_) m
  by_cases hν : ν = μ
  · subst ν
    rw [← weightSpaceToDual_apply R M _ f ⟨m, hm⟩, hf]
    rfl
  · exact apply_eq_zero_of_ne f.property hm (Ne.symm hν)

/-- The extension of a functional on `M_μ` by the projection of a weight module onto `M_μ` has
weight `μ`. -/
private theorem symm_comp_internalProjection_mem_weightSpace (hM : ⨆ ν, weightSpace R M ν = ⊤)
    (μ : Module.Dual K H) (φ : Module.Dual K (weightSpace R M μ)) :
    (toDual R M).symm (φ.comp (internalProjection (iSupIndep_weightSpace R M) hM μ)) ∈
      weightSpace R (ContravariantDual R M) μ := by
  rw [mem_weightSpace_iff_forall_apply_eq_zero R M hM]
  intro ν hν m hm
  rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
    internalProjection_apply_eq_zero_of_mem_of_ne _ _ hν hm, map_zero]

/-- On a weight module, every functional on a weight space extends to a dual weight vector. -/
theorem weightSpaceToDual_surjective (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H) :
    Function.Surjective (weightSpaceToDual R M μ) := fun φ =>
  ⟨⟨_, symm_comp_internalProjection_mem_weightSpace R M hM μ φ⟩, by
    ext m
    simp⟩

/-- For a weight module, the weight space of the contravariant dual is the dual of the original
weight space, without any finite-dimensionality assumption. -/
noncomputable def weightSpaceEquiv (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H) :
    weightSpace R (ContravariantDual R M) μ ≃ₗ[K] Module.Dual K (weightSpace R M μ) :=
  LinearEquiv.ofBijective (weightSpaceToDual R M μ)
    ⟨weightSpaceToDual_injective R M hM μ, weightSpaceToDual_surjective R M hM μ⟩

@[simp]
theorem weightSpaceEquiv_apply (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H)
    (f : weightSpace R (ContravariantDual R M) μ) (m : weightSpace R M μ) :
    weightSpaceEquiv R M hM μ f m = toDual R M f m := (rfl)

/-- The inverse of `weightSpaceEquiv` extends a functional on `M_μ` by the projection of the
weight module onto `M_μ`. -/
@[simp]
theorem toDual_weightSpaceEquiv_symm_apply (hM : ⨆ ν, weightSpace R M ν = ⊤)
    (μ : Module.Dual K H) (φ : Module.Dual K (weightSpace R M μ)) (m : M) :
    toDual R M ((weightSpaceEquiv R M hM μ).symm φ) m =
      φ (internalProjection (iSupIndep_weightSpace R M) hM μ m) := by
  have : (weightSpaceEquiv R M hM μ).symm φ =
      ⟨_, symm_comp_internalProjection_mem_weightSpace R M hM μ φ⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    ext m
    simp
  rw [this, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]

variable {N : Type*} [AddCommGroup N] [Module K N]
  [LieRingModule (PresentedLieAlgebra R) N] [LieModule K (PresentedLieAlgebra R) N]

/-- Transposition of a module homomorphism for the contravariant actions: the ordinary transpose
`LieModuleHom.dualMap`, pulled back along the Chevalley involution. -/
noncomputable def map (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) :
    ContravariantDual R N →ₗ⁅K,PresentedLieAlgebra R⁆ ContravariantDual R M :=
  g.dualMap.compLieHom (chevalleyInvolution R).toLieHom

@[simp]
theorem toDual_map (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) (f : ContravariantDual R N) (m : M) :
    toDual R M (map R M g f) m = toDual R N f (g m) := by
  -- `ContravariantDual` and `toDual` transport the underlying functional by defeq.
  -- Expose that functional before rewriting the pullback and transpose evaluations.
  change g.dualMap.compLieHom (chevalleyInvolution R).toLieHom (toDual R N f) m = _
  rw [LieModuleHom.coe_compLieHom, LieModuleHom.dualMap_apply]

@[simp]
theorem map_id : map R M LieModuleHom.id = LieModuleHom.id := by
  ext f m
  simp

variable {P : Type*} [AddCommGroup P] [Module K P]
  [LieRingModule (PresentedLieAlgebra R) P] [LieModule K (PresentedLieAlgebra R) P]

@[simp]
theorem map_comp (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) (g' : N →ₗ⁅K,PresentedLieAlgebra R⁆ P) :
    map R M (g'.comp g) = (map R M g).comp (map R N g') := by
  ext f m
  simp

end ContravariantDual

/-- The contravariant restricted dual: the sum of weight spaces of the full twisted algebraic dual.
In a weight module its elements have support in finitely many weights. It is a weight module,
by `iSup_weightSpace_iSupWeightSpace_eq_top`. -/
noncomputable abbrev contravariantRestrictedDual :
    LieSubmodule K (PresentedLieAlgebra R) (ContravariantDual R M) :=
  iSupWeightSpace R (ContravariantDual R M)

/-- For a weight module, the `μ`-weight space of the restricted dual is the dual of `M_μ`. -/
noncomputable def contravariantRestrictedDualWeightSpaceEquiv (hM : ⨆ ν, weightSpace R M ν = ⊤)
    (μ : Module.Dual K H) :
    weightSpace R (contravariantRestrictedDual R M) μ ≃ₗ[K] Module.Dual K (weightSpace R M μ) :=
  (weightSpaceISupWeightSpaceEquiv R (ContravariantDual R M) μ).trans
    (ContravariantDual.weightSpaceEquiv R M hM μ)

@[simp]
theorem contravariantRestrictedDualWeightSpaceEquiv_apply (hM : ⨆ ν, weightSpace R M ν = ⊤)
    (μ : Module.Dual K H) (f : weightSpace R (contravariantRestrictedDual R M) μ)
    (m : weightSpace R M μ) :
    contravariantRestrictedDualWeightSpaceEquiv R M hM μ f m =
      ContravariantDual.toDual R M ((f : contravariantRestrictedDual R M) :
        ContravariantDual R M) m := by
  rw [contravariantRestrictedDualWeightSpaceEquiv, LinearEquiv.trans_apply,
    ContravariantDual.weightSpaceEquiv_apply, coe_weightSpaceISupWeightSpaceEquiv]

/-- Extending a weight-space functional to the restricted dual uses the weight projection. -/
@[simp]
theorem toDual_contravariantRestrictedDualWeightSpaceEquiv_symm_apply
    (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H)
    (φ : Module.Dual K (weightSpace R M μ)) (m : M) :
    ContravariantDual.toDual R M
        (((contravariantRestrictedDualWeightSpaceEquiv R M hM μ).symm φ :
          contravariantRestrictedDual R M) : ContravariantDual R M) m =
      φ (internalProjection (iSupIndep_weightSpace R M) hM μ m) := by
  rw [contravariantRestrictedDualWeightSpaceEquiv, LinearEquiv.symm_trans_apply,
    coe_weightSpaceISupWeightSpaceEquiv_symm, ContravariantDual.toDual_weightSpaceEquiv_symm_apply]

/-- For a weight module the restricted dual has precisely the direct-sum carrier
`⨁ μ, (M_μ)*`, with no finiteness condition on the weight spaces. -/
noncomputable def contravariantRestrictedDualEquivDirectSum
    (hM : ⨆ ν, weightSpace R M ν = ⊤) :
    contravariantRestrictedDual R M ≃ₗ[K] ⨁ μ, Module.Dual K (weightSpace R M μ) :=
  (directSumEquivISupWeightSpace R (ContravariantDual R M)).symm.trans
    (DFinsupp.mapRange.linearEquiv (fun μ => ContravariantDual.weightSpaceEquiv R M hM μ))

/-- The direct-sum description restricts a homogeneous functional to its own weight space. -/
@[simp]
theorem contravariantRestrictedDualEquivDirectSum_apply_of [DecidableEq (Module.Dual K H)]
    (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H)
    (f : weightSpace R (ContravariantDual R M) μ) :
    contravariantRestrictedDualEquivDirectSum R M hM
        (directSumEquivISupWeightSpace R (ContravariantDual R M) (DirectSum.of _ μ f)) =
      DirectSum.of (fun ν => Module.Dual K (weightSpace R M ν)) μ
        (ContravariantDual.weightSpaceEquiv R M hM μ f) := by
  rw [contravariantRestrictedDualEquivDirectSum, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  exact DFinsupp.mapRange_single (hf := fun μ => map_zero _)

/-- The `μ`-coordinate of a restricted functional is its restriction to `M_μ`. -/
@[simp]
theorem contravariantRestrictedDualEquivDirectSum_apply (hM : ⨆ ν, weightSpace R M ν = ⊤)
    (f : contravariantRestrictedDual R M) (μ : Module.Dual K H) (m : weightSpace R M μ) :
    contravariantRestrictedDualEquivDirectSum R M hM f μ m =
      ContravariantDual.toDual R M (f : ContravariantDual R M) m := by
  classical
  obtain ⟨d, rfl⟩ := (directSumEquivISupWeightSpace R (ContravariantDual R M)).surjective f
  induction d using DirectSum.induction_on with
  | zero => simp
  | add d d' hd hd' => simp only [map_add, DirectSum.add_apply, LinearMap.add_apply,
      LieSubmodule.coe_add, hd, hd']
  | of ν g =>
    rw [contravariantRestrictedDualEquivDirectSum_apply_of, coe_directSumEquivISupWeightSpace,
      DirectSum.coeLinearMap_of]
    by_cases hν : ν = μ
    · subst ν
      simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hν), LinearMap.zero_apply,
        ContravariantDual.apply_eq_zero_of_ne g.property m.property hν]

/-- Evaluating the inverse direct-sum description on `M_μ` reads off the `μ`-coordinate. -/
@[simp]
theorem toDual_contravariantRestrictedDualEquivDirectSum_symm_apply
    (hM : ⨆ ν, weightSpace R M ν = ⊤) (φ : ⨁ μ, Module.Dual K (weightSpace R M μ))
    (μ : Module.Dual K H) (m : weightSpace R M μ) :
    ContravariantDual.toDual R M
        ((contravariantRestrictedDualEquivDirectSum R M hM).symm φ : ContravariantDual R M) m =
      φ μ m := by
  rw [← contravariantRestrictedDualEquivDirectSum_apply R M hM, LinearEquiv.apply_symm_apply]

variable {N : Type*} [AddCommGroup N] [Module K N]
  [LieRingModule (PresentedLieAlgebra R) N] [LieModule K (PresentedLieAlgebra R) N]

/-- The transpose homomorphism on the contravariant restricted duals: transposition restricted to
the sums of weight spaces. -/
noncomputable def contravariantRestrictedDualMap (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) :
    contravariantRestrictedDual R N →ₗ⁅K,PresentedLieAlgebra R⁆ contravariantRestrictedDual R M :=
  LieModuleHom.kacMoodyISupWeightSpaceMap (ContravariantDual.map R M g)

@[simp]
theorem coe_contravariantRestrictedDualMap (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N)
    (f : contravariantRestrictedDual R N) :
    (contravariantRestrictedDualMap R M g f : ContravariantDual R M) =
      ContravariantDual.map R M g f :=
  LieModuleHom.coe_kacMoodyISupWeightSpaceMap _ f

@[simp]
theorem contravariantRestrictedDualMap_id :
    contravariantRestrictedDualMap R M LieModuleHom.id = LieModuleHom.id := by
  simp [contravariantRestrictedDualMap]

variable {P : Type*} [AddCommGroup P] [Module K P]
  [LieRingModule (PresentedLieAlgebra R) P] [LieModule K (PresentedLieAlgebra R) P]

@[simp]
theorem contravariantRestrictedDualMap_comp (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N)
    (g' : N →ₗ⁅K,PresentedLieAlgebra R⁆ P) :
    contravariantRestrictedDualMap R M (g'.comp g) =
      (contravariantRestrictedDualMap R M g).comp (contravariantRestrictedDualMap R N g') := by
  simp [contravariantRestrictedDualMap]

/-! ## Contravariant forms

A bilinear form `B` on `M` is contravariant when `B ⁅x, m⁆ n = -B m ⁅ω x, n⁆` for the Chevalley
involution `ω`. -/

section ContravariantForm

variable {R M} {B : LinearMap.BilinForm K M}

omit [LieModule K (PresentedLieAlgebra R) M] in
/-- Cartan elements are self-adjoint for a contravariant form. -/
theorem apply_lie_cartanElement_of_contravariant
    (hB : ∀ x m n, B ⁅x, m⁆ n = -B m ⁅chevalleyInvolution R x, n⁆) (h : H) (m n : M) :
    B ⁅cartanElement R h, m⁆ n = B m ⁅cartanElement R h, n⁆ := by
  rw [hB, chevalleyInvolution_cartanElement, neg_lie, map_neg, neg_neg]

omit [LieModule K (PresentedLieAlgebra R) M] in
/-- The adjoint of the raising generator `eᵢ` for a contravariant form is the lowering generator
`fᵢ`. -/
theorem apply_lie_positiveGenerator_of_contravariant
    (hB : ∀ x m n, B ⁅x, m⁆ n = -B m ⁅chevalleyInvolution R x, n⁆) (i : I) (m n : M) :
    B ⁅positiveGenerator R i, m⁆ n = B m ⁅negativeGenerator R i, n⁆ := by
  rw [hB, chevalleyInvolution_positiveGenerator, neg_lie, map_neg, neg_neg]

omit [LieModule K (PresentedLieAlgebra R) M] in
/-- The adjoint of the lowering generator `fᵢ` for a contravariant form is the raising generator
`eᵢ`. -/
theorem apply_lie_negativeGenerator_of_contravariant
    (hB : ∀ x m n, B ⁅x, m⁆ n = -B m ⁅chevalleyInvolution R x, n⁆) (i : I) (m n : M) :
    B ⁅negativeGenerator R i, m⁆ n = B m ⁅positiveGenerator R i, n⁆ := by
  rw [hB, chevalleyInvolution_negativeGenerator, neg_lie, map_neg, neg_neg]

/-- **A contravariant form is contravariant for the enveloping algebra**: the adjoint of an
element `u` of `U(𝔤)` is its image under the Chevalley anti-involution. -/
theorem apply_representation_of_contravariant
    (hB : ∀ x m n, B ⁅x, m⁆ n = -B m ⁅chevalleyInvolution R x, n⁆)
    (u : UniversalEnvelopingAlgebra K (PresentedLieAlgebra R)) (m n : M) :
    B (UniversalEnvelopingAlgebra.representation K (PresentedLieAlgebra R) M u m) n =
      B m (UniversalEnvelopingAlgebra.representation K (PresentedLieAlgebra R) M
        (chevalleyAntiInvolution R u) n) := by
  induction u using UniversalEnvelopingAlgebra.induction_ι generalizing m n with
  | ι x =>
    rw [UniversalEnvelopingAlgebra.representation_ι_apply, hB, chevalleyAntiInvolution_ι, map_neg,
      LinearMap.neg_apply, UniversalEnvelopingAlgebra.representation_ι_apply, map_neg]
  | algebraMap c =>
    rw [chevalleyAntiInvolution_algebraMap, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul, LinearMap.smul_apply, map_smul]
  | add u v hu hv =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hu, hv, map_add,
      LinearMap.add_apply, map_add]
  | mul u v hu hv =>
    rw [map_mul, chevalleyAntiInvolution_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hu,
      hv]

/-- A bilinear form for which Cartan elements are self-adjoint, in particular a contravariant
form, sends a vector of weight `μ` to a functional of weight `μ` in the contravariant dual. -/
theorem ContravariantDual.symm_apply_mem_weightSpace
    (hB : ∀ h m n, B ⁅cartanElement R h, m⁆ n = B m ⁅cartanElement R h, n⁆)
    {μ : Module.Dual K H} {m : M} (hm : m ∈ weightSpace R M μ) :
    (ContravariantDual.toDual R M).symm (B m) ∈ weightSpace R (ContravariantDual R M) μ := by
  rw [ContravariantDual.mem_weightSpace_iff]
  intro h n
  rw [LinearEquiv.apply_symm_apply, ← hB, KacMoody.mem_weightSpace_iff.mp hm h, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

/-- **Weight spaces of distinct weights are orthogonal** for a bilinear form for which Cartan
elements are self-adjoint, in particular for a contravariant form. -/
theorem apply_eq_zero_of_mem_weightSpace_of_ne
    (hB : ∀ h m n, B ⁅cartanElement R h, m⁆ n = B m ⁅cartanElement R h, n⁆)
    {μ ν : Module.Dual K H} {m n : M} (hm : m ∈ weightSpace R M μ) (hn : n ∈ weightSpace R M ν)
    (hne : μ ≠ ν) : B m n = 0 := by
  have h0 := ContravariantDual.apply_eq_zero_of_ne
    (ContravariantDual.symm_apply_mem_weightSpace hB hm) hn hne
  rwa [LinearEquiv.apply_symm_apply] at h0

end ContravariantForm

end TauCeti.KacMoody
