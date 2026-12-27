/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Exterior powers of localized modules

If `f : M →ₗ[R] N` exhibits `N` as an extension of scalars to an `R`-algebra `A`, the
exterior power of `N` is the scalar extension of the exterior power of `M`. The comparison
sends `a ⊗ (m₁ ∧ ⋯ ∧ mₙ)` to `a • (f m₁ ∧ ⋯ ∧ f mₙ)` and is natural in maps commuting
with `f`, and it commutes with the wedge product of exterior powers
(`IsBaseChange.wedge_exteriorPowerEquiv_one_tmul`). Over an `A`-algebra `B`, it is compatible with
the identifications `B ⊗[A] N ≃ B ⊗[R] M` cancelling the base change
(`IsBaseChange.exteriorPower_cancelBaseChange`). The whole exterior algebra of `N` is likewise the
scalar extension of that of `M` (`IsBaseChange.exteriorAlgebra`).

In particular, a map on exterior powers sending each wedge to the wedge of the images is a
localization when `f` is a localization. This allows the sectionwise exterior power of a
quasicoherent sheaf to be computed on basic affine opens.

The construction combines Mathlib's `exteriorPower.baseChangeEquiv` with
`IsBaseChange.equiv` and `IsLocalizedModule.isBaseChange`.

## References

* [The Stacks Project, Lemma 10.13.6](https://stacks.math.columbia.edu/tag/0C6F).
-/

public section

open scoped TensorProduct

noncomputable section

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N] {f : M →ₗ[R] N}

namespace IsBaseChange

/-- Exterior powers commute with a specified scalar extension. -/
def exteriorPowerEquiv (h : IsBaseChange A f) (n : ℕ) :
    A ⊗[R] (⋀[R]^n M) ≃ₗ[A] ⋀[A]^n N :=
  (exteriorPower.baseChangeEquiv R M A n).trans (h.equiv.exteriorPower n)

/-- The scalar-extension comparison sends a pure tensor of a wedge to the scaled wedge of
the images. -/
@[simp]
theorem exteriorPowerEquiv_tmul_ιMulti (h : IsBaseChange A f) (n : ℕ) (a : A)
    (m : Fin n → M) :
    h.exteriorPowerEquiv n (a ⊗ₜ[R] exteriorPower.ιMulti R n m) =
      a • exteriorPower.ιMulti A n (fun i ↦ f (m i)) := by
  simp [exteriorPowerEquiv, Function.comp_def]

/-- The inverse comparison sends the wedge of the images to the tensor with coefficient one. -/
@[simp]
theorem exteriorPowerEquiv_symm_ιMulti (h : IsBaseChange A f) (n : ℕ) (m : Fin n → M) :
    (h.exteriorPowerEquiv n).symm (exteriorPower.ιMulti A n (fun i ↦ f (m i))) =
      1 ⊗ₜ[R] exteriorPower.ιMulti R n m := by
  apply (h.exteriorPowerEquiv n).injective
  simp

/-- The comparison map `⋀[R]^n M → ⋀[A]^n N`, `x ↦ h.exteriorPowerEquiv n (1 ⊗ x)`, which sends
`m₁ ∧ ⋯ ∧ mₙ` to `f m₁ ∧ ⋯ ∧ f mₙ`, exhibits `⋀[A]^n N` as the base change of `⋀[R]^n M` to
`A`. -/
theorem exteriorPower (h : IsBaseChange A f) (n : ℕ) :
    IsBaseChange A ((h.exteriorPowerEquiv n).toLinearMap.restrictScalars R ∘ₗ
      TensorProduct.mk R A (⋀[R]^n M) 1) :=
  .of_equiv (h.exteriorPowerEquiv n) fun _ ↦ rfl

/-- **Exterior algebras commute with base change**: if `f : M → N` exhibits `N` as the base change
of `M` to `A`, then the algebra homomorphism `⋀[R] M → ⋀[A] N` extending `f` exhibits `⋀[A] N` as
the base change of `⋀[R] M` to `A`. -/
theorem exteriorAlgebra (h : IsBaseChange A f) {g : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra A N}
    (hg : ∀ m, g (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι A (f m)) :
    IsBaseChange A g.toLinearMap := by
  have he : Function.Bijective (ExteriorAlgebra.map h.equiv.toLinearMap) :=
    ⟨ExteriorAlgebra.map_injective
      ⟨h.equiv.symm.toLinearMap, LinearMap.ext h.equiv.symm_apply_apply⟩,
      ExteriorAlgebra.map_surjective_iff.mpr h.equiv.surjective⟩
  refine .of_equiv ((ExteriorAlgebra.baseChangeEquiv R M A).trans
    (AlgEquiv.ofBijective _ he)).toLinearEquiv fun x ↦ ?_
  simp only [AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply, AlgEquiv.coe_ofBijective,
    AlgHom.toLinearMap_apply]
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp [← IsScalarTower.algebraMap_apply]
  | ι m => simp [ExteriorAlgebra.baseChangeEquiv_apply, hg]
  | mul x y hx hy =>
    simp only [← Algebra.TensorProduct.includeRight_apply, map_mul] at hx hy ⊢
    rw [hx, hy]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- **Exterior powers commute with cancelling a base change.** For an `A`-algebra `B`, the two
identifications of `⋀[B]^n (B ⊗[A] N)` with `B ⊗[R] ⋀[R]^n M`, through `⋀[B]^n (B ⊗[R] M)` and
through `B ⊗[A] ⋀[A]^n N`, agree. -/
theorem exteriorPower_cancelBaseChange (h : IsBaseChange A f) (n : ℕ) (B : Type*) [CommRing B]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    ((h.cancelBaseChange B B).exteriorPower n).trans (exteriorPower.baseChangeEquiv R M B n).symm =
      (exteriorPower.baseChangeEquiv A N B n).symm.trans
        ((h.exteriorPower n).cancelBaseChange B B) := by
  have hspan : Submodule.span B (Set.range fun m : M ↦ (1 : B) ⊗ₜ[A] f m) = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    induction x using h.tensorProduct_induction B with
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul b m =>
      rw [← mul_one b, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  refine LinearEquiv.toLinearMap_injective
    (LinearMap.ext_on (exteriorPower.ιMulti_span_of_span B n _ hspan) ?_)
  rintro _ ⟨v, hv, rfl⟩
  choose m hm using fun i ↦ hv ⟨i, rfl⟩
  obtain rfl : v = fun i ↦ (1 : B) ⊗ₜ[A] f (m i) := funext fun i ↦ (hm i).symm
  have hwedge := (h.exteriorPower n).cancelBaseChange_tmul B (1 : B) (exteriorPower.ιMulti R n m)
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_toLinearMap, exteriorPowerEquiv_tmul_ιMulti, one_smul] at hwedge
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.exteriorPower_apply_ιMulti, Function.comp_def, cancelBaseChange_tmul,
    exteriorPower.baseChangeEquiv_symm_ιMulti_one_tmul, hwedge]

/-- The scalar-extension comparison of exterior powers commutes with the wedge product:
`1 ⊗ x ∧ 1 ⊗ y = 1 ⊗ (x ∧ y)`. -/
theorem wedge_exteriorPowerEquiv_one_tmul (h : IsBaseChange A f) {k l : ℕ} (x : ⋀[R]^k M)
    (y : ⋀[R]^l M) :
    exteriorPower.wedge A N k l (h.exteriorPowerEquiv k (1 ⊗ₜ x))
        (h.exteriorPowerEquiv l (1 ⊗ₜ y)) =
      h.exteriorPowerEquiv (k + l) (1 ⊗ₜ exteriorPower.wedge R M k l x y) := by
  apply Subtype.ext
  simp only [exteriorPowerEquiv, LinearEquiv.trans_apply, exteriorPower.coe_wedge,
    LinearEquiv.coe_exteriorPower_apply, TauCeti.exteriorPower.coe_baseChangeEquiv_tmul,
    ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

variable {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N']
  [Module R N'] [Module A N'] [IsScalarTower R A N'] {f' : M' →ₗ[R] N'}

/-- The exterior-power scalar-extension comparison is natural in commuting maps of the
original and extended modules. -/
theorem exteriorPowerEquiv_naturality (h : IsBaseChange A f) (h' : IsBaseChange A f')
    (n : ℕ) (g : M →ₗ[R] M') (g' : N →ₗ[A] N')
    (comm : (g'.restrictScalars R) ∘ₗ f = f' ∘ₗ g) :
    (exteriorPower.map n g') ∘ₗ (h.exteriorPowerEquiv n).toLinearMap =
      (h'.exteriorPowerEquiv n).toLinearMap ∘ₗ (exteriorPower.map n g).baseChange A := by
  -- Only the proof uses this restricted scalar action, to apply the universal properties
  -- of tensor products and exterior powers; the naturality statement is `A`-linear.
  let extR : Module R (⋀[A]^n N') := Module.compHom _ (algebraMap R A)
  let extTower : @IsScalarTower R A (⋀[A]^n N') _
      (⋀[A]^n N').module.toSMul extR.toSMul :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  -- Explicit scalar structures prevent the submodule's inherited scalar actions from
  -- replacing those of the restriction-of-scalars module.
  apply @TensorProduct.AlgebraTensorModule.ext R A A (⋀[R]^n M) (⋀[A]^n N')
    _ _ _ _ _ _ _ _ _ _ extR _ extTower
  intro a x
  have hw : (((exteriorPower.map n g') ∘ₗ (h.exteriorPowerEquiv n).toLinearMap).restrictScalars R)
      ∘ₗ TensorProduct.mk R A (⋀[R]^n M) a =
      (((h'.exteriorPowerEquiv n).toLinearMap ∘ₗ
        (exteriorPower.map n g).baseChange A).restrictScalars R)
        ∘ₗ TensorProduct.mk R A (⋀[R]^n M) a := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro m
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
      exteriorPowerEquiv_tmul_ιMulti, LinearMap.baseChange_tmul,
      exteriorPower.map_apply_ιMulti, map_smul]
    congr 2
    exact funext fun i ↦ LinearMap.congr_fun comm (m i)
  exact LinearMap.congr_fun hw x

end IsBaseChange

namespace LinearMap

variable {S : Submonoid R} [IsLocalization S A] (f) [IsLocalizedModule S f]

/-- A map that sends wedges to the wedges of a localization map is itself a localization.
The scalar structure on the exterior power is retained as a parameter so this also applies
to restriction-of-scalars presentations of the target. Its tower uses the scalar action of
that module explicitly: the actions inferred directly from the submodule carrier need not
be the scalar projections of the caller's `Module R` instance. -/
theorem isLocalizedModule_exteriorPower (n : ℕ) [extR : Module R (⋀[A]^n N)]
    [extTower : @IsScalarTower R A (⋀[A]^n N) _ (⋀[A]^n N).module.toSMul extR.toSMul]
    (g : ⋀[R]^n M →ₗ[R] ⋀[A]^n N)
    (hg : ∀ m : Fin n → M,
      g (exteriorPower.ιMulti R n m) = exteriorPower.ιMulti A n (fun i ↦ f (m i))) :
    IsLocalizedModule S g := by
  -- Preserve `extR` and its tower when passing to the scalar-extension characterization.
  rw [@isLocalizedModule_iff_isBaseChange R _ S A _ _ _ (⋀[R]^n M) _ _
    (⋀[A]^n N) _ extR _ extTower g]
  refine @IsBaseChange.of_equiv R (⋀[R]^n M) (⋀[A]^n N) A _ _ _ _ _ _ extR _ extTower g
    ((IsLocalizedModule.isBaseChange S A f).exteriorPowerEquiv n) ?_
  have h :
      ((IsLocalizedModule.isBaseChange S A f).exteriorPowerEquiv n).toLinearMap.restrictScalars R
        ∘ₗ TensorProduct.mk R A (⋀[R]^n M) 1 = g := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro m
    simpa only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
      IsBaseChange.exteriorPowerEquiv_tmul_ιMulti, one_smul] using (hg m).symm
  exact fun x ↦ LinearMap.congr_fun h x

end LinearMap
