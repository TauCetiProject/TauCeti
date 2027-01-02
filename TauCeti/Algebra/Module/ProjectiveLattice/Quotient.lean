/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.AwayNatCast
public import TauCeti.Algebra.Module.Submodule.Commensurable
import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Subquotient

/-!
# Quotients of finite projective lattices

Let `B` be a commutative ring, `K` a localization of `B` and `Λ ⊆ Λ'` finite projective lattices in
a `K`-module `V` (`TauCeti.ProjectiveLattice`). Their quotient `Λ' ⧸ Λ` is the cokernel of a map of
finite projective `B`-modules which becomes an isomorphism over `K`. For the Witt vectors
`B = W(R)` of a perfect ring `R`, `K = W(R)[1/p]` and `Λ' = W(R)ⁿ`, it is the module whose type
bounds the lattice `Λ` in the Witt vector affine Grassmannian of `GL_n`.

This file defines the quotient for any two lattices, as `Λ' ⧸ (Λ ∩ Λ')`, and shows that for
`Λ ⊆ Λ'` it commutes with base change of lattices along `B → B'`, although `B'` need not be flat
over `B`: the base change `B' ⊗[B] (Λ' ⧸ Λ)` is the quotient of the base changed lattices. Over a
Noetherian ring of dimension at most one the quotient has finite length.

For the standard lattice `Bᶥ ⊆ Kᶥ` and an ideal `I` of `B`, the reduction modulo `I` is `(B ⧸ I)ᶥ`.

## Main declarations

* `TauCeti.ProjectiveLattice.RelQuotient Λ' Λ`: the quotient `Λ' ⧸ (Λ ∩ Λ')`.
* `TauCeti.ProjectiveLattice.relQuotientBaseChangeEquiv`: the base change of `Λ' ⧸ Λ` is the
  quotient of the base changes of `Λ'` and `Λ`.
* `TauCeti.ProjectiveLattice.relQuotientAwayNatCastBaseChangeEquiv`: the same for lattices in
  `B[1/n]^ι` and the base change along a ring map `B → B'`.
* `TauCeti.ProjectiveLattice.lTensor_mkQ_eq_zero_iff`: the kernel of `B' ⊗ Λ' → B' ⊗ (Λ' ⧸ Λ)`
  corresponds to the base change of `Λ`.
* `TauCeti.ProjectiveLattice.standardQuotientEquiv`: the reduction of the standard lattice modulo an
  ideal `I` is `(B ⧸ I)ᶥ`.
* `TauCeti.ProjectiveLattice.toPiRelQuotient`: the diagonal map `F → ∏ i, L ⧸ Λ i` for `F ≤ L`,
  whose kernel is `F ∩ ⋂ i, Λ i` (`TauCeti.ProjectiveLattice.ker_toPiRelQuotient`).
* `TauCeti.ProjectiveLattice.quotientRangeToPiRelQuotientBaseChangeEquiv`: the cokernel of this
  map commutes with base change;
  `TauCeti.ProjectiveLattice.quotientRangeToPiRelQuotientAwayNatCastBaseChangeEquiv` is the case of
  lattices in `B[1/n]^ι` and a ring map `B → B'`.
* `TauCeti.ProjectiveLattice.span_range_mk_single_eq_top`: the standard basis vectors span the
  quotient of the standard lattice by a lattice.
* `TauCeti.ProjectiveLattice.isFiniteLength_relQuotient`: over a Noetherian ring of dimension at
  most one, the quotient of two lattices has finite length.
* `TauCeti.ProjectiveLattice.commensurable`: over such a ring, any two lattices are commensurable.
* `TauCeti.ProjectiveLattice.length_relQuotient_eq_add`: lengths of quotients add up in a chain
  of lattices.
* `TauCeti.ProjectiveLattice.length_quotient_iInf_add_length_quotient_range_toPiRelQuotient`: the
  colength in `F` of `F ∩ ⋂ i, Λ i`, in terms of the diagonal map.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

open TensorProduct

namespace TauCeti.ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]

/-- The quotient `Λ' ⧸ (Λ ∩ Λ')` of two lattices in the same `K`-module, which is `Λ' ⧸ Λ` when
`Λ ≤ Λ'`. An abbreviation, so that the module structure and its instances are available. -/
abbrev RelQuotient (Λ' Λ : ProjectiveLattice B K V) : Type _ :=
  Λ'.toSubmodule ⧸ Λ.toSubmodule.comap Λ'.toSubmodule.subtype

/-- The quotient `Λ' ⧸ (Λ ∩ Λ')` is trivial exactly when `Λ' ≤ Λ`. -/
theorem subsingleton_relQuotient_iff {Λ' Λ : ProjectiveLattice B K V} :
    Subsingleton (RelQuotient Λ' Λ) ↔ Λ' ≤ Λ := by
  rw [Submodule.Subquotient.subsingleton_iff, toSubmodule_le_toSubmodule]

/-- The classes of the standard basis vectors span the quotient of the standard lattice by `Λ`. -/
theorem span_range_mk_single_eq_top {κ : Type*} [Finite κ] [DecidableEq κ]
    [FaithfulSMul B K] (Λ : ProjectiveLattice B K (κ → K)) :
    Submodule.span B (Set.range fun j : κ ↦ (Submodule.Quotient.mk
      ⟨Pi.single j 1, single_one_mem_standard j⟩ : RelQuotient (standard B K κ) Λ)) = ⊤ := by
  have h : Submodule.span B (Set.range fun j : κ ↦
      (⟨Pi.single j 1, single_one_mem_standard j⟩ : (standard B K κ).toSubmodule)) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff _ single_one_mem_standard).2
      toSubmodule_standard_eq_span.symm
  rw [← Submodule.range_mkQ, LinearMap.range_eq_map, ← h, Submodule.map_span, ← Set.range_comp]
  -- Both families send `j` to the class of the `j`-th standard basis vector.
  rfl

/-- Equal lattices have equal quotients: the identity of `V` induces the isomorphism. -/
private noncomputable def relQuotientEquivOfEq {Λ₁ Λ₁' Λ₂ Λ₂' : ProjectiveLattice B K V}
    (h' : Λ₁' = Λ₂') (h : Λ₁ = Λ₂) : RelQuotient Λ₁' Λ₁ ≃ₗ[B] RelQuotient Λ₂' Λ₂ :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (congrArg toSubmodule h')) <| by
    subst h' h
    simp

private theorem relQuotientEquivOfEq_mk {Λ₁ Λ₁' Λ₂ Λ₂' : ProjectiveLattice B K V}
    (h' : Λ₁' = Λ₂') (h : Λ₁ = Λ₂) (x : Λ₁'.toSubmodule) :
    relQuotientEquivOfEq h' h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x, h' ▸ x.property⟩ := by
  subst h' h
  simp [relQuotientEquivOfEq]

section FiniteLength

variable [IsNoetherianRing B] [Ring.KrullDimLE 1 B] (S : Submonoid B) [IsLocalization S K]
include S

/-- Over a Noetherian ring `B` of dimension at most one with a localization `K`, the quotient of two
finite projective lattices has finite length. -/
theorem isFiniteLength_relQuotient (Λ' Λ : ProjectiveLattice B K V) :
    IsFiniteLength B (RelQuotient Λ' Λ) := by
  obtain ⟨s, hs, h⟩ := exists_smul_mem S Λ' Λ
  -- The quotient is a finite module over the ring `B ⧸ Ann(Λ')`, in which `s` is regular.
  let J := Module.annihilator B Λ'.toSubmodule
  have hJ : Module.IsTorsionBySet B (RelQuotient Λ' Λ) J :=
    (Module.isTorsionBySet_iff_subset_annihilator B _).mpr
      (LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _))
  let := hJ.module
  have := hJ.isScalarTower (S := B)
  have : Module.Finite (B ⧸ J) (RelQuotient Λ' Λ) := .of_restrictScalars_finite B _ _
  have : IsNoetherianRing (B ⧸ J) :=
    isNoetherianRing_of_surjective B _ (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : Ring.KrullDimLE 1 (B ⧸ J) := Ring.krullDimLE_iff.mpr
    ((ringKrullDim_quotient_le J).trans (Ring.krullDimLE_iff.mp inferInstance))
  have hreg : Ideal.Quotient.mk J s ∈ nonZeroDivisors (B ⧸ J) := by
    refine mem_nonZeroDivisors_iff_right.mpr fun c hc ↦ ?_
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator] at hc
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Module.mem_annihilator.mpr fun x ↦ ?_)
    refine Subtype.ext ((IsLocalization.map_units K ⟨s, hs⟩).smul_left_cancel.mp ?_)
    simpa [mul_comm c s, mul_smul] using congrArg Subtype.val (hc x)
  have hfin := isFiniteLength_of_nonZeroDivisor_mem_annihilator (M := RelQuotient Λ' Λ)
    (Module.mem_annihilator.mpr fun y ↦ ?_) hreg
  · rw [← Module.length_ne_top_iff] at hfin ⊢
    rwa [Module.length_eq_of_surjective (R := B ⧸ J) Ideal.Quotient.mk_surjective]
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h x x.property)

/-- Over a Noetherian ring `B` of dimension at most one with a localization `K`, any two finite
projective lattices are commensurable. -/
theorem commensurable (Λ Λ' : ProjectiveLattice B K V) :
    Λ.toSubmodule.Commensurable Λ'.toSubmodule :=
  Submodule.commensurable_def.mpr
    ⟨isFiniteLength_relQuotient S Λ Λ', isFiniteLength_relQuotient S Λ' Λ⟩

end FiniteLength

/-- For lattices `Λ₁ ≤ Λ₂ ≤ Λ₃`, the length of `Λ₃ ⧸ Λ₁` is the sum of those of `Λ₂ ⧸ Λ₁` and
`Λ₃ ⧸ Λ₂`. -/
theorem length_relQuotient_eq_add {Λ₁ Λ₂ Λ₃ : ProjectiveLattice B K V} (h₁₂ : Λ₁ ≤ Λ₂)
    (h₂₃ : Λ₂ ≤ Λ₃) :
    Module.length B (RelQuotient Λ₃ Λ₁) =
      Module.length B (RelQuotient Λ₂ Λ₁) + Module.length B (RelQuotient Λ₃ Λ₂) :=
  length_quotient_comap_subtype_eq_add (toSubmodule_le_toSubmodule.mpr h₁₂)
    (toSubmodule_le_toSubmodule.mpr h₂₃)

/-- For lattices `F ≤ L`, the diagonal map from `F` to the product of the quotients
`L ⧸ (Λ i ∩ L)`. Its kernel is the intersection of `F` with the `Λ i`. -/
def toPiRelQuotient {κ : Type*} {F L : ProjectiveLattice B K V}
    (Λ : κ → ProjectiveLattice B K V) (hF : F ≤ L) :
    F.toSubmodule →ₗ[B] ∀ i, RelQuotient L (Λ i) :=
  LinearMap.pi fun i ↦ ((Λ i).toSubmodule.comap L.toSubmodule.subtype).mkQ ∘ₗ
    Submodule.inclusion (toSubmodule_le_toSubmodule.mpr hF)

/-- The components of the diagonal map are the quotient maps `L → L ⧸ (Λ i ∩ L)` restricted to
`F`. -/
@[simp]
theorem toPiRelQuotient_apply {κ : Type*} {F L : ProjectiveLattice B K V}
    (Λ : κ → ProjectiveLattice B K V) (hF : F ≤ L) (x : F.toSubmodule) (i : κ) :
    toPiRelQuotient Λ hF x i =
      Submodule.Quotient.mk (Submodule.inclusion (toSubmodule_le_toSubmodule.mpr hF) x) :=
  (rfl)

/-- The kernel of the diagonal map is the intersection of `F` with the `Λ i`. -/
@[simp]
theorem ker_toPiRelQuotient {κ : Type*} {F L : ProjectiveLattice B K V}
    (Λ : κ → ProjectiveLattice B K V) (hF : F ≤ L) :
    LinearMap.ker (toPiRelQuotient Λ hF) =
      (⨅ i, (Λ i).toSubmodule).comap F.toSubmodule.subtype := by
  ext x
  simp [LinearMap.mem_ker, funext_iff, Submodule.Quotient.mk_eq_zero]

/-- For a lattice `F ≤ L` and finitely many lattices `Λ i`, the length of `F ⧸ (F ∩ ⋂ i, Λ i)` and
the length of the cokernel of the diagonal map `F → ∏ i, L ⧸ (Λ i ∩ L)` add up to the length of the
product. -/
theorem length_quotient_iInf_add_length_quotient_range_toPiRelQuotient {κ : Type*} [Fintype κ]
    {F L : ProjectiveLattice B K V} (Λ : κ → ProjectiveLattice B K V) (hF : F ≤ L) :
    Module.length B (F.toSubmodule ⧸ (⨅ i, (Λ i).toSubmodule).comap F.toSubmodule.subtype) +
      Module.length B ((∀ i, RelQuotient L (Λ i)) ⧸ LinearMap.range (toPiRelQuotient Λ hF)) =
      ∑ i, Module.length B (RelQuotient L (Λ i)) := by
  rw [toPiRelQuotient]
  exact Submodule.length_quotient_iInf_add_length_quotient_range _ _

/-- Equal lattices have equal cokernels of the diagonal maps. -/
private noncomputable def quotientRangeToPiRelQuotientEquivOfEq {κ : Type*}
    {F F' L L' : ProjectiveLattice B K V} {Λ Λ' : κ → ProjectiveLattice B K V} (hF : F ≤ L)
    (hF' : F' ≤ L') (eF : F = F') (eL : L = L') (eΛ : ∀ i, Λ i = Λ' i) :
    ((∀ i, RelQuotient L (Λ i)) ⧸ LinearMap.range (toPiRelQuotient Λ hF)) ≃ₗ[B]
      (∀ i, RelQuotient L' (Λ' i)) ⧸ LinearMap.range (toPiRelQuotient Λ' hF') :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.piCongrRight fun i ↦ relQuotientEquivOfEq eL (eΛ i)) <| by
    obtain rfl : Λ = Λ' := funext eΛ
    subst eF eL
    rw [← LinearMap.range_comp]
    refine congrArg LinearMap.range (LinearMap.ext fun x ↦ funext fun i ↦ ?_)
    simp [relQuotientEquivOfEq_mk, Submodule.inclusion_apply]

section BaseChange

variable {B' K' V' : Type*} [CommRing B'] [CommRing K'] [Algebra B' K']
variable [AddCommGroup V'] [Module B' V'] [Module K' V'] [IsScalarTower B' K' V']
variable [Algebra B B'] [Algebra K K'] [Algebra B K'] [IsScalarTower B K K']
  [IsScalarTower B B' K']
variable [Module B V'] [Module K V'] [IsScalarTower K K' V'] [IsScalarTower B K V']
  [IsScalarTower B B' V'] [IsScalarTower B K' V']
variable (S : Submonoid B) [IsLocalization S K]
  [IsLocalization (Algebra.algebraMapSubmonoid B' S) K'] [FaithfulSMul B' K']

/-- For `Λ ≤ Λ'`, the isomorphism of `B' ⊗[B] Λ'` with the base change of `Λ'` carries the image of
`B' ⊗[B] Λ` onto the base change of `Λ`. -/
private theorem map_baseChangeEquiv_range_lTensor {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    {Λ Λ' : ProjectiveLattice B K V} (h : Λ ≤ Λ') :
    (LinearMap.range (AlgebraTensorModule.lTensor B' B'
      ((Λ.toSubmodule.comap Λ'.toSubmodule.subtype).subtype.restrictScalars B))).map
        (Λ'.baseChangeEquiv B' S hf).toLinearMap =
      (Λ.baseChange B' S hf).toSubmodule.comap (Λ'.baseChange B' S hf).toSubmodule.subtype := by
  let e := (Submodule.comapSubtypeEquivOfLe
    (toSubmodule_le_toSubmodule.mpr h)).baseChange B B' _ _
  -- Inside `V'`, both sides are the range of `B' ⊗[B] Λ → V'`.
  have hcomp : (Λ'.baseChange B' S hf).toSubmodule.subtype ∘ₗ
      (Λ'.baseChangeEquiv B' S hf).toLinearMap ∘ₗ AlgebraTensorModule.lTensor B' B'
        ((Λ.toSubmodule.comap Λ'.toSubmodule.subtype).subtype.restrictScalars B) =
      baseChangeMap f Λ ∘ₗ e.toLinearMap := by
    ext x
    simp [e]
  have hle : (Λ.baseChange B' S hf).toSubmodule ≤ (Λ'.baseChange B' S hf).toSubmodule :=
    toSubmodule_le_toSubmodule.mpr (baseChange_mono S hf h)
  refine Submodule.map_injective_of_injective (Submodule.injective_subtype _) ?_
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle, ← LinearMap.range_comp,
    ← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top _ e.range,
    range_baseChangeMap, ← toSubmodule_baseChange S hf Λ]

/-- **Quotients of lattices commute with base change.** For lattices `Λ ≤ Λ'`, the base change
`B' ⊗[B] (Λ' ⧸ Λ)` is the quotient of the base changes of `Λ'` and `Λ`. No flatness of `B'` over
`B` is needed. -/
noncomputable def relQuotientBaseChangeEquiv {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    {Λ Λ' : ProjectiveLattice B K V} (h : Λ ≤ Λ') :
    B' ⊗[B] RelQuotient Λ' Λ ≃ₗ[B'] RelQuotient (Λ'.baseChange B' S hf) (Λ.baseChange B' S hf) :=
  (AlgebraTensorModule.tensorQuotientEquiv B' B B' _).trans
    (Submodule.Quotient.equiv _ _ (Λ'.baseChangeEquiv B' S hf)
      (map_baseChangeEquiv_range_lTensor S hf h))

@[simp]
theorem relQuotientBaseChangeEquiv_tmul_mk {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    {Λ Λ' : ProjectiveLattice B K V} (h : Λ ≤ Λ') (b : B') (x : Λ'.toSubmodule) :
    relQuotientBaseChangeEquiv S hf h (b ⊗ₜ Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨b • f x,
        Submodule.smul_mem _ b (apply_mem_baseChange S hf x.property)⟩ := by
  rw [relQuotientBaseChangeEquiv, LinearEquiv.trans_apply,
    AlgebraTensorModule.tensorQuotientEquiv_apply_tmul, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply]
  exact congrArg _ (Subtype.ext (baseChangeEquiv_tmul S hf Λ' b x))

/-- For finitely many lattices `Λ i ≤ L`, the base change of `∏ i, L ⧸ Λ i` is the product of the
quotients of the base changed lattices. -/
private noncomputable def piRelQuotientBaseChangeEquiv {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    {κ : Type*} [Finite κ] {L : ProjectiveLattice B K V} {Λ : κ → ProjectiveLattice B K V}
    (hΛ : ∀ i, Λ i ≤ L) : B' ⊗[B] (∀ i, RelQuotient L (Λ i)) ≃ₗ[B']
      ∀ i, RelQuotient (L.baseChange B' S hf) ((Λ i).baseChange B' S hf) :=
  letI := Fintype.ofFinite κ
  letI := Classical.decEq κ
  (TensorProduct.piRight B B' B' _).trans
    (LinearEquiv.piCongrRight fun i ↦ relQuotientBaseChangeEquiv S hf (hΛ i))

private theorem piRelQuotientBaseChangeEquiv_tmul {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    {κ : Type*} [Finite κ] {L : ProjectiveLattice B K V} {Λ : κ → ProjectiveLattice B K V}
    (hΛ : ∀ i, Λ i ≤ L) (b : B') (y : ∀ i, RelQuotient L (Λ i)) (i : κ) :
    piRelQuotientBaseChangeEquiv S hf hΛ (b ⊗ₜ y) i =
      relQuotientBaseChangeEquiv S hf (hΛ i) (b ⊗ₜ y i) := by
  simp only [piRelQuotientBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]

/-- The base change of the diagonal map is the diagonal map of the base changed lattices. -/
private theorem piRelQuotientBaseChangeEquiv_tmul_toPiRelQuotient {f : V →ₗ[K] V'}
    (hf : IsBaseChange K' f) {κ : Type*} [Finite κ] {F L : ProjectiveLattice B K V}
    {Λ : κ → ProjectiveLattice B K V} (hF : F ≤ L) (hΛ : ∀ i, Λ i ≤ L) (b : B')
    (x : F.toSubmodule) :
    piRelQuotientBaseChangeEquiv S hf hΛ (b ⊗ₜ toPiRelQuotient Λ hF x) =
      toPiRelQuotient (fun i ↦ (Λ i).baseChange B' S hf) (baseChange_mono S hf hF)
        (F.baseChangeEquiv B' S hf (b ⊗ₜ x)) := by
  ext i
  rw [piRelQuotientBaseChangeEquiv_tmul, toPiRelQuotient_apply, toPiRelQuotient_apply,
    relQuotientBaseChangeEquiv_tmul_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  simp only [Submodule.coe_inclusion, baseChangeEquiv_tmul]

private theorem map_piRelQuotientBaseChangeEquiv_range_lTensor {f : V →ₗ[K] V'}
    (hf : IsBaseChange K' f) {κ : Type*} [Finite κ] {F L : ProjectiveLattice B K V}
    {Λ : κ → ProjectiveLattice B K V} (hF : F ≤ L) (hΛ : ∀ i, Λ i ≤ L) :
    (LinearMap.range (AlgebraTensorModule.lTensor B' B'
      ((LinearMap.range (toPiRelQuotient Λ hF)).subtype.restrictScalars B))).map
        (piRelQuotientBaseChangeEquiv S hf hΛ).toLinearMap =
      LinearMap.range (toPiRelQuotient (fun i ↦ (Λ i).baseChange B' S hf)
        (baseChange_mono S hf hF)) := by
  have he (b : B') := piRelQuotientBaseChangeEquiv_tmul_toPiRelQuotient S hf hF hΛ b
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simpa only [map_add] using add_mem hz hw
    | tmul b x =>
      obtain ⟨_, x, rfl⟩ := x
      exact ⟨_, (he b x).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (F.baseChangeEquiv B' S hf).surjective y
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simpa only [map_add] using add_mem hz hw
    | tmul b x => exact ⟨_, ⟨b ⊗ₜ ⟨_, x, rfl⟩, rfl⟩, he b x⟩

/-- **The cokernel of the diagonal map commutes with base change.** For a lattice `F ≤ L` and
finitely many lattices `Λ i ≤ L`, the base change to `B'` of the cokernel of `F → ∏ i, L ⧸ Λ i` is
the cokernel of the diagonal map of the base changed lattices, although the quotient of `F` by the
intersection of the `Λ i` need not commute with base change. -/
noncomputable def quotientRangeToPiRelQuotientBaseChangeEquiv {f : V →ₗ[K] V'}
    (hf : IsBaseChange K' f) {κ : Type*} [Finite κ] {F L : ProjectiveLattice B K V}
    {Λ : κ → ProjectiveLattice B K V} (hF : F ≤ L) (hΛ : ∀ i, Λ i ≤ L) :
    B' ⊗[B] ((∀ i, RelQuotient L (Λ i)) ⧸ LinearMap.range (toPiRelQuotient Λ hF)) ≃ₗ[B']
      (∀ i, RelQuotient (L.baseChange B' S hf) ((Λ i).baseChange B' S hf)) ⧸
        LinearMap.range (toPiRelQuotient (fun i ↦ (Λ i).baseChange B' S hf)
          (baseChange_mono S hf hF)) :=
  (AlgebraTensorModule.tensorQuotientEquiv B' B B' _).trans
    (Submodule.Quotient.equiv _ _ (piRelQuotientBaseChangeEquiv S hf hΛ)
      (map_piRelQuotientBaseChangeEquiv_range_lTensor S hf hF hΛ))

/-- The comparison is induced by those of the quotients `L ⧸ Λ i`. -/
@[simp]
theorem quotientRangeToPiRelQuotientBaseChangeEquiv_tmul_mk {f : V →ₗ[K] V'}
    (hf : IsBaseChange K' f) {κ : Type*} [Finite κ] {F L : ProjectiveLattice B K V}
    {Λ : κ → ProjectiveLattice B K V} (hF : F ≤ L) (hΛ : ∀ i, Λ i ≤ L) (b : B')
    (y : ∀ i, RelQuotient L (Λ i)) :
    quotientRangeToPiRelQuotientBaseChangeEquiv S hf hF hΛ (b ⊗ₜ Submodule.Quotient.mk y) =
      Submodule.Quotient.mk fun i ↦ relQuotientBaseChangeEquiv S hf (hΛ i) (b ⊗ₜ y i) := by
  rw [quotientRangeToPiRelQuotientBaseChangeEquiv, LinearEquiv.trans_apply,
    AlgebraTensorModule.tensorQuotientEquiv_apply_tmul, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]
  exact congrArg _ (funext (piRelQuotientBaseChangeEquiv_tmul S hf hΛ b y))

end BaseChange

section AwayNatCast

variable {B B' : Type*} [CommRing B] [CommRing B'] {n : ℕ} {ι : Type*} [Finite ι] (f : B →+* B')
  [FaithfulSMul B' (Localization.Away (n : B'))]

/-- For lattices `Λ ≤ Λ'` in `B[1/n]^ι` and a ring map `f : B →+* B'`, the base change
`B' ⊗[B] (Λ' ⧸ Λ)` along `f` is the quotient of the base changes of `Λ'` and `Λ`
(`TauCeti.ProjectiveLattice.awayNatCastBaseChange`). -/
noncomputable def relQuotientAwayNatCastBaseChangeEquiv
    {Λ Λ' : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (h : Λ ≤ Λ') :
    letI := f.toAlgebra
    B' ⊗[B] RelQuotient Λ' Λ ≃ₗ[B']
      RelQuotient (Λ'.awayNatCastBaseChange f) (Λ.awayNatCastBaseChange f) :=
  letI := f.toAlgebra
  letI := (Localization.awayNatCastMap n f).toAlgebra
  haveI := Localization.isScalarTower_awayNatCastMap n f
  haveI := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  (relQuotientBaseChangeEquiv (B' := B') (Submonoid.powers (n : B))
    (.finitePow ι (.linearMap (Localization.Away (n : B)) (Localization.Away (n : B')))) h).trans
      (relQuotientEquivOfEq (awayNatCastBaseChange_eq_baseChange f Λ').symm
        (awayNatCastBaseChange_eq_baseChange f Λ).symm)

/-- The comparison sends `b ⊗ [x]` to the class of `b` times the coordinatewise image of `x`. -/
@[simp]
theorem relQuotientAwayNatCastBaseChangeEquiv_tmul_mk
    {Λ Λ' : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (h : Λ ≤ Λ') (b : B') (x : Λ'.toSubmodule) :
    letI := f.toAlgebra
    relQuotientAwayNatCastBaseChangeEquiv f h (b ⊗ₜ Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨b • (Localization.awayNatCastMap n f).compLeft ι x,
        Submodule.smul_mem _ b (compLeft_mem_awayNatCastBaseChange f x.property)⟩ := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  rw [relQuotientAwayNatCastBaseChangeEquiv, LinearEquiv.trans_apply,
    relQuotientBaseChangeEquiv_tmul_mk, relQuotientEquivOfEq_mk]
  refine congrArg _ (Subtype.ext (congrArg (b • ·) (funext fun i ↦ ?_)))
  simp [RingHom.algebraMap_toAlgebra]

/-- The comparison sends the class of `z ∈ B' ⊗ Λ'` to the class of its image in `B'[1/n]^ι`. -/
@[simp]
theorem relQuotientAwayNatCastBaseChangeEquiv_lTensor_mkQ
    {Λ Λ' : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (h : Λ ≤ Λ') :
    letI := f.toAlgebra
    ∀ z : B' ⊗[B] Λ'.toSubmodule,
      relQuotientAwayNatCastBaseChangeEquiv f h ((Submodule.mkQ _).lTensor B' z) =
        Submodule.Quotient.mk (Λ'.awayNatCastBaseChangeEquiv f z) := by
  let := f.toAlgebra
  intro z
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw, Submodule.Quotient.mk_add]
  | tmul b x =>
    rw [LinearMap.lTensor_tmul, Submodule.mkQ_apply, relQuotientAwayNatCastBaseChangeEquiv_tmul_mk]
    exact congrArg _ (Subtype.ext (Λ'.awayNatCastBaseChangeEquiv_tmul f b x).symm)

/-- For `Λ ≤ Λ'`, an element of `B' ⊗ Λ'` has class zero in `B' ⊗ (Λ' ⧸ Λ)` exactly when its image
in `B'[1/n]^ι` lies in the base change of `Λ`. -/
theorem lTensor_mkQ_eq_zero_iff
    {Λ Λ' : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (h : Λ ≤ Λ') :
    letI := f.toAlgebra
    ∀ {z : B' ⊗[B] Λ'.toSubmodule},
      (Submodule.mkQ (Λ.toSubmodule.comap Λ'.toSubmodule.subtype)).lTensor B' z = 0 ↔
        (Λ'.awayNatCastBaseChangeEquiv f z : ι → Localization.Away (n : B')) ∈
          (Λ.awayNatCastBaseChange f).toSubmodule := by
  let := f.toAlgebra
  intro z
  rw [← (relQuotientAwayNatCastBaseChangeEquiv f h).map_eq_zero_iff,
    relQuotientAwayNatCastBaseChangeEquiv_lTensor_mkQ, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply]

/-- For a lattice `F ≤ L` and finitely many lattices `Λ i ≤ L` in `B[1/n]^ι`, the cokernel of the
diagonal map `F → ∏ i, L ⧸ Λ i` commutes with base change along a ring map `f : B →+* B'`. This is
`TauCeti.ProjectiveLattice.quotientRangeToPiRelQuotientBaseChangeEquiv` for the algebra structures
defined by `f`. -/
noncomputable def quotientRangeToPiRelQuotientAwayNatCastBaseChangeEquiv {κ : Type*} [Finite κ]
    {F L : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ : κ → ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (hF : F ≤ L) (hΛ : ∀ i, Λ i ≤ L) :
    letI := f.toAlgebra
    B' ⊗[B] ((∀ i, RelQuotient L (Λ i)) ⧸ LinearMap.range (toPiRelQuotient Λ hF)) ≃ₗ[B']
      (∀ i, RelQuotient (L.awayNatCastBaseChange f) ((Λ i).awayNatCastBaseChange f)) ⧸
        LinearMap.range (toPiRelQuotient (fun i ↦ (Λ i).awayNatCastBaseChange f)
          (awayNatCastBaseChange_mono f hF)) :=
  letI := f.toAlgebra
  letI := (Localization.awayNatCastMap n f).toAlgebra
  haveI := Localization.isScalarTower_awayNatCastMap n f
  haveI := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  (quotientRangeToPiRelQuotientBaseChangeEquiv (B' := B') (Submonoid.powers (n : B))
    (.finitePow ι (.linearMap (Localization.Away (n : B)) (Localization.Away (n : B'))))
      hF hΛ).trans
      (quotientRangeToPiRelQuotientEquivOfEq _ _ (awayNatCastBaseChange_eq_baseChange f F).symm
        (awayNatCastBaseChange_eq_baseChange f L).symm
          fun i ↦ (awayNatCastBaseChange_eq_baseChange f (Λ i)).symm)

/-- The comparison is induced by those of the quotients `L ⧸ Λ i`. -/
@[simp]
theorem quotientRangeToPiRelQuotientAwayNatCastBaseChangeEquiv_tmul_mk {κ : Type*} [Finite κ]
    {F L : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ : κ → ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (hF : F ≤ L) (hΛ : ∀ i, Λ i ≤ L) (b : B') (y : ∀ i, RelQuotient L (Λ i)) :
    letI := f.toAlgebra
    quotientRangeToPiRelQuotientAwayNatCastBaseChangeEquiv f hF hΛ
        (b ⊗ₜ Submodule.Quotient.mk y) =
      Submodule.Quotient.mk fun i ↦
        relQuotientAwayNatCastBaseChangeEquiv f (hΛ i) (b ⊗ₜ y i) := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  rw [quotientRangeToPiRelQuotientAwayNatCastBaseChangeEquiv, LinearEquiv.trans_apply,
    quotientRangeToPiRelQuotientBaseChangeEquiv_tmul_mk, quotientRangeToPiRelQuotientEquivOfEq,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [LinearEquiv.piCongrRight_apply, relQuotientAwayNatCastBaseChangeEquiv,
    LinearEquiv.trans_apply]

end AwayNatCast

section Standard

variable {B : Type*} (K : Type*) [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  (I : Ideal B) (ι : Type*) [Finite ι]

/-- **The reduction of the standard lattice.** For an ideal `I` of `B`, the quotient of the standard
lattice `Bᶥ ⊆ Kᶥ` by its multiple by `I` is `(B ⧸ I)ᶥ`: both are the base change of `Bᶥ` to
`B ⧸ I`. -/
noncomputable def standardQuotientEquiv :
    ((standard B K ι).toSubmodule ⧸ I • (⊤ : Submodule B (standard B K ι).toSubmodule)) ≃ₗ[B ⧸ I]
      (ι → B ⧸ I) :=
  (I.isBaseChange_mkQ_smul_top _).equiv.symm.trans
    (IsBaseChange.comp_equiv (standardEquiv B K ι).symm _
      (.finitePow ι (.linearMap B (B ⧸ I)))).equiv

/-- `standardQuotientEquiv` sends the class of the vector of the standard lattice with coordinates
`x i` to the vector with coordinates `x i` modulo `I`. -/
@[simp]
theorem standardQuotientEquiv_mk_standardEquiv (x : ι → B) :
    standardQuotientEquiv K I ι (Submodule.Quotient.mk (standardEquiv B K ι x)) =
      fun i ↦ Ideal.Quotient.mk I (x i) := by
  have h := (I.isBaseChange_mkQ_smul_top _).equiv_symm_apply (standardEquiv B K ι x)
  rw [Submodule.mkQ_apply] at h
  rw [standardQuotientEquiv, LinearEquiv.trans_apply, h, IsBaseChange.equiv_tmul, one_smul]
  ext i
  simp

end Standard

end TauCeti.ProjectiveLattice
