/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Datum
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Lattice

/-!
# PEL data

Let `(B, V, O_B, 𝓛)` be an EL datum over `O` and let `b ↦ b*` be an involution of `B`. A *PEL datum*
adds a nondegenerate alternating form `(·, ·)` on `V` with `(b v, w) = (v, b* w)`, such that `O_B`
is stable under the involution and `𝓛` contains the dual lattice

`Λ* = {v ∈ V | (v, w) ∈ O for all w ∈ Λ}`

of each of its members. It is the linear algebra input of the local models of Rapoport and Zink for
the group of `B`-linear similitudes of `V`.

Duality reverses inclusions and satisfies `(b Λ)* = (b*)⁻¹ Λ*` for the units `b` normalizing `O_B`.
More precisely, `b Λ ⊆ Λ'` if and only if `b* Λ'* ⊆ Λ*` once the lattices are reflexive, and then
multiplication by `b*` from `Λ'*` to `Λ*` is the adjoint of multiplication by `b` from `Λ` to `Λ'`.

## Main definitions

* `TauCeti.PELDatum O K B V`: PEL data.
* `TauCeti.PELDatum.dual`: the dual `Λ*` of a lattice of the datum.
* `TauCeti.PELDatum.homothety`: over a valuation ring `O`, the datum `B = K`, `O_B = O` with
  `𝓛 = {c Λ | c ∈ Kˣ}` for a lattice `Λ` whose dual is a multiple of `Λ`.

## Main results

* `TauCeti.ELDatum.star_mem_order`: the stability of `O_B` under the involution follows from the
  other conditions if `B` acts faithfully on `V` and `K` is the fraction field of `O`.
* `TauCeti.PELDatum.dual_smul`: `(b Λ)* = (b*)⁻¹ Λ*`.
* `TauCeti.PELDatum.dual_dual`: `Λ** = Λ` if `Λ` is reflexive, for instance if `O` is a discrete
  valuation ring, and `K` is the fraction field of `O`.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Definition 3.18.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Appendix to Lecture 21.
-/

public section

open scoped Pointwise

namespace TauCeti

/-- A *PEL datum* `(B, *, V, (·, ·), O_B, 𝓛)` over a ring `O` and a field `K` which is an
`O`-algebra: an EL datum `(B, V, O_B, 𝓛)` with a nondegenerate alternating form on `V` for which the
involution of `B` gives the adjoint, such that `O_B` is stable under the involution and `𝓛` contains
the dual lattices of its members. -/
@[ext]
structure PELDatum (O K B V : Type*) [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B]
    [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
    [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] extends ELDatum O K B V where
  /-- The alternating form on `V`. -/
  form : LinearMap.BilinForm K V
  /-- The form is alternating. -/
  isAlt : form.IsAlt
  /-- The form is nondegenerate. -/
  nondegenerate : form.Nondegenerate
  /-- The involution gives the adjoint for the form: `(b v, w) = (v, b* w)`. -/
  form_smul_left : ∀ (b : B) (v w : V), form (b • v) w = form v (star b • w)
  /-- The order `O_B` is stable under the involution. If `B` acts faithfully on `V` and `K`
  is the fraction field of `O`, this follows from the other conditions, by
  `TauCeti.ELDatum.star_mem_order`. -/
  star_mem : ∀ a ∈ order, star a ∈ order
  /-- The set `𝓛` contains the dual lattices of its members. -/
  dual_mem : ∀ Λ ∈ lattices, form.dualSubmodule Λ ∈ lattices

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V]

omit [StarRing B] in
/-- If `B` acts faithfully on `V` and `K` is the fraction field of `O`, the condition `star_mem` in
the definition of a PEL datum follows from the others: the involution maps the maximal order `O_B`
into itself. -/
theorem ELDatum.star_mem_order [InvolutiveStar B] [IsFractionRing O K] [FaithfulSMul B V]
    (D : ELDatum O K B V) (form : LinearMap.BilinForm K V)
    (form_smul_left : ∀ (b : B) (v w : V), form (b • v) w = form v (star b • w))
    (dual_mem : ∀ Λ ∈ D.lattices, form.dualSubmodule Λ ∈ D.lattices) {a : B} (ha : a ∈ D.order) :
    star a ∈ D.order := by
  obtain ⟨Λ⟩ : Nonempty D.Lattice := inferInstance
  -- The order `O_B` is the stabilizer of the dual lattice `Λ*`, and `a*` preserves `Λ*` because `a`
  -- preserves `Λ`.
  let Λ' : D.Lattice := ⟨_, dual_mem _ Λ.toSubmodule_mem⟩
  refine Λ'.mem_order_iff.2 fun v hv w hw ↦ ?_
  rw [form_smul_left, star_star]
  exact hv _ (Λ.smul_mem ha hw)

namespace PELDatum

variable (D : PELDatum O K B V)

/-- Moving a scalar from the second argument of the form to the first. -/
theorem form_smul_right (b : B) (v w : V) : D.form v (b • w) = D.form (star b • v) w := by
  rw [D.form_smul_left, star_star]

/-- The involution of the order `O_B` of a PEL datum. -/
instance : StarRing D.order where
  star a := ⟨star a, D.star_mem a a.property⟩
  star_involutive a := Subtype.ext <| star_star (a : B)
  star_mul a a' := Subtype.ext <| star_mul (a : B) a'
  star_add a a' := Subtype.ext <| star_add (a : B) a'

@[simp]
theorem coe_star_order (a : D.order) : ((star a : D.order) : B) = star (a : B) :=
  rfl

/-- The involution of the group of units normalizing the order `O_B` of a PEL datum. -/
instance : StarMul D.normalizer where
  star b := ⟨star b, Submodule.star_mem_conjStabilizer D.star_mem b.property⟩
  star_involutive b := Subtype.ext <| star_star (b : Bˣ)
  star_mul b c := Subtype.ext <| star_mul (b : Bˣ) c

@[simp]
theorem coe_star_normalizer (b : D.normalizer) : ((star b : D.normalizer) : Bˣ) = star (b : Bˣ) :=
  rfl

/-- The dual lattice `Λ*` of a lattice of a PEL datum. -/
def dual (Λ : D.Lattice) : D.Lattice :=
  ⟨D.form.dualSubmodule Λ.toSubmodule, D.dual_mem _ Λ.toSubmodule_mem⟩

@[simp]
theorem toSubmodule_dual (Λ : D.Lattice) :
    (D.dual Λ).toSubmodule = D.form.dualSubmodule Λ.toSubmodule :=
  (rfl)

theorem mem_dual {Λ : D.Lattice} {v : V} :
    v ∈ (D.dual Λ).toSubmodule ↔ ∀ w ∈ Λ.toSubmodule, D.form v w ∈ (1 : Submodule O K) := by
  rw [toSubmodule_dual, LinearMap.BilinForm.mem_dualSubmodule]

/-- Duality of lattices reverses inclusions. -/
theorem dual_antitone : Antitone D.dual := fun Λ Λ' h ↦ by
  rw [← ELDatum.Lattice.toSubmodule_le_toSubmodule, toSubmodule_dual, toSubmodule_dual]
  exact D.form.dualSubmodule_anti (ELDatum.Lattice.toSubmodule_le_toSubmodule.2 h)

/-- Every lattice of a PEL datum is contained in its double dual. -/
theorem le_dual_dual (Λ : D.Lattice) : Λ ≤ D.dual (D.dual Λ) := by
  rw [← ELDatum.Lattice.toSubmodule_le_toSubmodule]
  intro v hv
  rw [mem_dual]
  intro w hw
  rw [← D.isAlt.neg_eq, neg_mem_iff]
  exact D.mem_dual.1 hw v hv

/-- If multiplication by `b` maps `Λ` into `Λ'`, then multiplication by `b*` maps `Λ'*` into
`Λ*`. -/
theorem star_smul_dual_le {b : D.normalizer} {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ') :
    star b • D.dual Λ' ≤ D.dual Λ := by
  rw [ELDatum.Lattice.smul_le_iff] at h ⊢
  intro v hv
  rw [mem_dual]
  intro w hw
  rw [coe_star_normalizer, Units.coe_star, ← D.form_smul_right]
  exact D.mem_dual.1 hv _ (h w hw)

/-- The dual of `b Λ` is `(b*)⁻¹ Λ*`. -/
theorem dual_smul (b : D.normalizer) (Λ : D.Lattice) :
    D.dual (b • Λ) = (star b)⁻¹ • D.dual Λ := by
  refine le_antisymm ?_ ?_
  · simpa using (ELDatum.Lattice.smul_le_smul_iff (star b)⁻¹).2
      (D.star_smul_dual_le (le_refl (b • Λ)))
  · simpa using D.star_smul_dual_le (inv_smul_smul b Λ).le

section Reflexive

variable [IsFractionRing O K]

/-- If `K` is the fraction field of `O`, a reflexive lattice of a PEL datum agrees with its double
dual. Every lattice is projective, and so reflexive, if `O` is a Prüfer domain, for instance a
discrete valuation ring. -/
@[simp]
theorem dual_dual (Λ : D.Lattice) [Module.IsReflexive O Λ.toSubmodule] :
    D.dual (D.dual Λ) = Λ := by
  have hσ (r : O) : RingHom.id K (algebraMap O K r) ∈ (1 : Submodule O K) :=
    Submodule.mem_one.2 ⟨r, rfl⟩
  apply ELDatum.Lattice.ext
  rw [toSubmodule_dual, toSubmodule_dual,
    ← LinearMap.dualSubmodule_eq_bilinFormDualSubmodule _ hσ,
    ← LinearMap.dualSubmodule_eq_bilinFormDualSubmodule _ hσ]
  exact LinearMap.dualSubmodule_dualSubmodule_of_isReflexive (ε := -1)
    (fun v w ↦ by simp [D.isAlt.neg_eq]) D.nondegenerate.1 _

/-- If `K` is the fraction field of `O` and `Λ` is reflexive, `Λ* ⊆ Λ'*` if and only if
`Λ' ⊆ Λ`. -/
@[simp]
theorem dual_le_dual_iff {Λ Λ' : D.Lattice} [Module.IsReflexive O Λ.toSubmodule] :
    D.dual Λ ≤ D.dual Λ' ↔ Λ' ≤ Λ :=
  ⟨fun h ↦ (D.le_dual_dual Λ').trans <| by simpa using D.dual_antitone h,
    fun h ↦ D.dual_antitone h⟩

/-- If `K` is the fraction field of `O` and `Λ'` is reflexive, multiplication by `b*` maps `Λ'*`
into `Λ*` if and only if multiplication by `b` maps `Λ` into `Λ'`. -/
@[simp]
theorem star_smul_dual_le_iff {b : D.normalizer} {Λ Λ' : D.Lattice}
    [Module.IsReflexive O Λ'.toSubmodule] : star b • D.dual Λ' ≤ D.dual Λ ↔ b • Λ ≤ Λ' :=
  ⟨fun h ↦ ((ELDatum.Lattice.smul_le_smul_iff b).2 (D.le_dual_dual Λ)).trans <| by
    simpa using D.star_smul_dual_le h, D.star_smul_dual_le⟩

end Reflexive

section Homothety

variable [IsDomain O] [ValuationRing O] [IsFractionRing O K] [StarRing K] [TrivialStar K]

/-- Let `V` be a vector space over the fraction field `K` of a valuation ring `O`, with a
nondegenerate alternating form, and let `Λ` be a lattice in `V` whose dual is a multiple of `Λ`. The
scalar multiples of `Λ` form a PEL datum for `B = K` with the trivial involution and `O_B = O`. When
`O` is a discrete valuation ring, this is the datum of the group of symplectic similitudes of `V` at
hyperspecial level. -/
def homothety (form : LinearMap.BilinForm K V) (hform : form.IsAlt) (hnd : form.Nondegenerate)
    (Λ : Submodule O V) [Λ.IsFullLattice K] (c : Kˣ) (hΛ : form.dualSubmodule Λ = c • Λ) :
    PELDatum O K K V where
  toELDatum := ELDatum.homothety Λ
  form := form
  isAlt := hform
  nondegenerate := hnd
  form_smul_left b v w := by simp
  star_mem a ha := by rwa [star_trivial]
  dual_mem := by
    intro _ hΛ'
    obtain ⟨d, rfl⟩ := ELDatum.mem_lattices_homothety.1 hΛ'
    refine ELDatum.mem_lattices_homothety.2 ⟨d⁻¹ * c, ?_⟩
    rw [mul_smul, ← hΛ]
    ext v
    -- Here `Kˣ` acts on submodules through `K`, and in the lemma as a group acting on `V`. The two
    -- actions agree by definition (`Units.smul_def`), but not syntactically.
    refine Submodule.mem_pointwise_smul_iff_inv_smul_mem.trans ?_
    simp [LinearMap.BilinForm.mem_dualSubmodule, Units.smul_def,
      Submodule.mem_smul_pointwise_iff_exists]

variable {form : LinearMap.BilinForm K V} {hform : form.IsAlt} {hnd : form.Nondegenerate}
  {Λ : Submodule O V} [Λ.IsFullLattice K] {c : Kˣ} {hΛ : form.dualSubmodule Λ = c • Λ}

@[simp]
theorem homothety_toELDatum :
    (homothety form hform hnd Λ c hΛ).toELDatum = ELDatum.homothety Λ :=
  (rfl)

@[simp]
theorem homothety_form : (homothety form hform hnd Λ c hΛ).form = form :=
  (rfl)

end Homothety

end PELDatum

end TauCeti
