/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LowDimTopology.Heegaard.Knot.CurveHomology
public import Mathlib.GroupTheory.Torsion
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-!
# Seifert classes and the normalization of the Alexander grading

Let `(Σ, α, β, w, z)` be a doubly pointed Heegaard diagram of a knot `K` in a closed
`3`-manifold `Y`. Two generators `x`, `y` carry the class `ε(x, y) ∈ H₁(Y ∖ K)` of
`TauCeti.LowDimTopology.Heegaard.Knot.CurveHomology`, and when they are joined by a Whitney disk
`φ` this class is `(n_z(φ) - n_w(φ)) μ`, a multiple of the meridian `μ`. Generators in different
spin^c structures of `Y` are joined by no disk, and their relative Alexander grading is not
determined by the diagram alone. When `K` is null-homologous, Ozsváth and Szabó normalize it by
a Seifert surface `F`: intersection with `F` is a homomorphism `H₁(Y ∖ K) → ℤ` sending `μ` to `1`,
and the Alexander grading difference of `x` and `y` is the intersection number of `ε(x, y)` with
`F`. Another Seifert surface `F'` differs from `F` by a closed surface, whose intersection pairing
only sees the image of a class in `H₁(Y)`; so the two normalizations differ by a homomorphism
`H₁(Y) → ℤ` evaluated on `ε(x, y) ∈ H₁(Y)`, and they agree on generators in the same spin^c
structure.

This file develops this normalization for the incidence data `TauCeti.HeegaardRegionSystem`, with
`TauCeti.HeegaardRegionSystem.KnotCurveHomology w z` in the role of `H₁(Y ∖ K)` and
`TauCeti.HeegaardRegionSystem.CurveHomology` in the role of `H₁(Y)`. A *Seifert class* is an
additive homomorphism `φ` from `KnotCurveHomology w z` to `ℤ` with `φ(μ) = 1`
(`TauCeti.HeegaardRegionSystem.IsSeifertClass`), and the Alexander grading difference it
normalizes is `φ(ε(x, y))`. The identification of a Seifert class with the intersection pairing
of an actual Seifert surface is geometric and is not formalized here.

A Seifert class gives `φ(ε(x, y)) = n_z(D) - n_w(D)` for every domain `D` from `x` to `y`, so it
agrees with the relative Alexander grading on generators joined by a domain. Across spin^c
structures, `x ↦ φ(ε(x, x₀))` is an Alexander function for `w`, with no hypothesis that the
generators are joined by domains: the hat differential of the diagram pointed at `w` is filtered
by it on the whole chain group. A Seifert class forces the meridian to have infinite order, hence
the periodic Alexander values to vanish, and it splits the knot complement as
`KnotCurveHomology w z ≃+ ℤ × CurveHomology`, the combinatorial counterpart of
`H₁(Y ∖ K) ≅ ℤ μ ⊕ H₁(Y)` for a null-homologous knot. Conversely, when `CurveHomology` is a
projective `ℤ`-module, as for a diagram of a knot in `S³`, a Seifert class exists exactly when
the meridian has infinite order.

**Change of choice.** The Seifert classes form a torsor under `CurveHomology →+ ℤ`: adding
`ψ ∘ toCurveHomology` to a Seifert class gives a Seifert class, and any two Seifert classes differ
by `ψ ∘ toCurveHomology` for a unique `ψ`. So two normalizations of the Alexander grading differ
by `ψ(ε(x, y))` with `ε(x, y) ∈ CurveHomology`, and when `CurveHomology` is torsion, as for a
rational homology sphere, the Seifert class is unique.

## Main definitions

* `TauCeti.HeegaardRegionSystem.IsSeifertClass`: a homomorphism `KnotCurveHomology w z →+ ℤ`
  sending the meridian to `1`.
* `TauCeti.HeegaardRegionSystem.IsSeifertClass.knotCurveHomologyEquivProd`: the splitting
  `KnotCurveHomology w z ≃+ ℤ × CurveHomology` given by a Seifert class.

## Main results

* `TauCeti.HeegaardRegionSystem.IsSeifertClass.apply_knotEpsilon_eq`: `φ(ε(x, y)) =
  n_z(D) - n_w(D)` for every domain `D` from `x` to `y`.
* `TauCeti.HeegaardRegionSystem.IsSeifertClass.apply_knotEpsilon_eq_relativeAlexanderGrading`:
  on generators in the same spin^c structure, `φ(ε(x, y))` is the relative Alexander grading.
* `TauCeti.HeegaardRegionSystem.IsSeifertClass.isAlexanderFunction`: `x ↦ φ(ε(x, x₀))` is an
  Alexander function for `w`.
* `TauCeti.HeegaardRegionSystem.IsSeifertClass.periodicAlexanderValues_eq_bot`: a Seifert class
  forces the periodic Alexander values to vanish.
* `TauCeti.HeegaardRegionSystem.exists_isSeifertClass_iff` and
  `TauCeti.HeegaardRegionSystem.exists_isSeifertClass_iff_periodicAlexanderValues_eq_bot`:
  existence of a Seifert class when `CurveHomology` is projective.
* `TauCeti.HeegaardRegionSystem.IsSeifertClass.existsUnique_eq_add_comp_toCurveHomology`: two
  Seifert classes differ by a unique homomorphism `CurveHomology →+ ℤ`.
* `TauCeti.HeegaardRegionSystem.IsSeifertClass.exists_forall_apply_knotEpsilon_eq_add`: the
  change-of-choice law `φ'(ε(x, y)) = φ(ε(x, y)) + ψ(ε(x, y))`.
* `TauCeti.HeegaardRegionSystem.IsSeifertClass.eq_of_isAddTorsion`: uniqueness of the Seifert
  class when `CurveHomology` is torsion.

The trefoil diagram has a unique Seifert class
(`TauCeti.HeegaardRegionSystem.existsUnique_isSeifertClass_trefoil`, in
`TauCeti.LowDimTopology.Heegaard.Trefoil`).

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §2.3: relative spin^c structures of
  a doubly pointed diagram and the Alexander grading of a null-homologous knot normalized by a
  Seifert surface.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint) (w z : Basepoint)

/-- A *Seifert class* of the knot presented by the doubly pointed diagram `(H, w, z)`: an additive
homomorphism `φ` from `KnotCurveHomology w z`, the model of `H₁(Y ∖ K)`, to `ℤ` which sends the
meridian to `1`. For an actual null-homologous knot, intersection with a Seifert surface is such a
homomorphism, and `φ(ε(x, y))` is the Alexander grading difference of `x` and `y` that it
normalizes. -/
def IsSeifertClass (φ : H.KnotCurveHomology w z →+ ℤ) : Prop :=
  φ (H.knotMeridian w z) = 1

variable {H w z} {φ φ' : H.KnotCurveHomology w z →+ ℤ}

/-- Unfold the definition of a Seifert class. -/
theorem isSeifertClass_iff : H.IsSeifertClass w z φ ↔ φ (H.knotMeridian w z) = 1 :=
  Iff.rfl

namespace IsSeifertClass

/-- A Seifert class sends `k μ` to `k`. -/
theorem apply_zsmul_knotMeridian (hφ : H.IsSeifertClass w z φ) (k : ℤ) :
    φ (k • H.knotMeridian w z) = k := by
  rw [map_zsmul, isSeifertClass_iff.mp hφ, smul_eq_mul, mul_one]

/-- **The Alexander grading normalized by a Seifert class.** For every domain `D` from `x` to `y`,
`φ(ε(x, y)) = n_z(D) - n_w(D)`. -/
theorem apply_knotEpsilon_eq (hφ : H.IsSeifertClass w z φ) {x y : H.Generator}
    {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    φ (H.knotEpsilon w z x y) = D (H.basepoint z) - D (H.basepoint w) := by
  rw [hD.knotEpsilon_eq, hφ.apply_zsmul_knotMeridian]

/-- A Seifert class forces the meridian to have infinite order. -/
theorem not_isOfFinAddOrder_knotMeridian (hφ : H.IsSeifertClass w z φ) :
    ¬IsOfFinAddOrder (H.knotMeridian w z) := by
  rw [← injective_zsmul_iff_not_isOfFinAddOrder]
  intro k l hkl
  simpa only [hφ.apply_zsmul_knotMeridian] using congrArg φ hkl

/-- A Seifert class forces `w` and `z` to lie in different regions: otherwise the meridian
vanishes. -/
theorem basepoint_ne (hφ : H.IsSeifertClass w z φ) : H.basepoint w ≠ H.basepoint z := by
  intro h
  exact hφ.not_isOfFinAddOrder_knotMeridian
    (knotMeridian_eq_zero_of_basepoint_eq h ▸ IsOfFinAddOrder.zero)

/-- A Seifert class forces the periodic Alexander values to vanish, so that the relative
Alexander grading of generators joined by a domain is an integer. -/
theorem periodicAlexanderValues_eq_bot (hφ : H.IsSeifertClass w z φ) :
    H.periodicAlexanderValues w z = ⊥ := by
  by_contra h
  exact hφ.not_isOfFinAddOrder_knotMeridian
    ((isOfFinAddOrder_knotMeridian_iff hφ.basepoint_ne).mpr h)

/-- On generators in the same spin^c structure, the Alexander grading normalized by a Seifert
class is the relative Alexander grading. -/
theorem apply_knotEpsilon_eq_relativeAlexanderGrading (hφ : H.IsSeifertClass w z φ)
    {x y : H.Generator} (h : H.epsilon x y = 0) :
    φ (H.knotEpsilon w z x y) = H.relativeAlexanderGrading w z x y := by
  rw [knotEpsilon_eq_relativeAlexanderGrading_smul h, hφ.apply_zsmul_knotMeridian]

/-- **The Alexander filtration across spin^c structures.** In a diagram whose basepoints are `w`
and `z`, the Alexander grading `x ↦ φ(ε(x, x₀))` normalized by a Seifert class is an Alexander
function for `w`: `A(x) - A(y) = n_z(D)` for every domain `D` from `x` to `y` avoiding `w`. No
generator needs to be joined to the others by domains. -/
theorem isAlexanderFunction [Fintype Basepoint] (hφ : H.IsSeifertClass w z φ)
    (hB : ∀ b, b = w ∨ b = z) (x₀ : H.Generator) :
    H.IsAlexanderFunction (fun _ : Unit => w) (fun x => φ (H.knotEpsilon w z x x₀)) := by
  rw [isAlexanderFunction_iff]
  intro x y D hD hw
  have hwz : w ≠ z := fun h => hφ.basepoint_ne (congrArg H.basepoint h)
  rw [← map_sub, ← knotEpsilon_add_knotEpsilon x y x₀, add_sub_cancel_right,
    hφ.apply_knotEpsilon_eq hD,
    Fintype.sum_eq_add w z hwz fun b hb => absurd (hB b) (not_or.mpr hb)]
  simp only [hw ()]
  ring

/-- **The splitting of the knot complement.** A Seifert class `φ` identifies `KnotCurveHomology w z`
with `ℤ × CurveHomology` by `a ↦ (φ a, toCurveHomology a)`, the combinatorial counterpart of
`H₁(Y ∖ K) ≅ ℤ μ ⊕ H₁(Y)` for a null-homologous knot. -/
noncomputable def knotCurveHomologyEquivProd (hφ : H.IsSeifertClass w z φ) :
    H.KnotCurveHomology w z ≃+ ℤ × H.CurveHomology :=
  AddEquiv.ofBijective (φ.prod (KnotCurveHomology.toCurveHomology H w z)) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun a ha => ?_, fun ⟨k, c⟩ => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp ha
      obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp
        (KnotCurveHomology.ker_toCurveHomology ▸ (AddMonoidHom.mem_ker.mpr h2))
      simp only [AddMonoidHom.prod_apply, Prod.fst_zero, hφ.apply_zsmul_knotMeridian] at h1
      rw [h1, zero_smul]
    · obtain ⟨a, rfl⟩ := KnotCurveHomology.toCurveHomology_surjective (H := H) (w := w) (z := z) c
      refine ⟨a + (k - φ a) • H.knotMeridian w z, ?_⟩
      simp [hφ.apply_zsmul_knotMeridian]

@[simp]
theorem knotCurveHomologyEquivProd_apply (hφ : H.IsSeifertClass w z φ)
    (a : H.KnotCurveHomology w z) :
    hφ.knotCurveHomologyEquivProd a = (φ a, KnotCurveHomology.toCurveHomology H w z a) :=
  (rfl)

/-! ### Change of choice -/

/-- Adding a homomorphism of `CurveHomology` to a Seifert class gives a Seifert class. -/
theorem add_comp_toCurveHomology (hφ : H.IsSeifertClass w z φ)
    (ψ : H.CurveHomology →+ ℤ) :
    H.IsSeifertClass w z (φ + ψ.comp (KnotCurveHomology.toCurveHomology H w z)) := by
  simp [isSeifertClass_iff.mp hφ, isSeifertClass_iff]

/-- **Seifert classes form a torsor.** Two Seifert classes differ by `ψ ∘ toCurveHomology` for a
unique homomorphism `ψ : CurveHomology →+ ℤ`, the combinatorial counterpart of two Seifert
surfaces differing by a closed surface. -/
theorem existsUnique_eq_add_comp_toCurveHomology (hφ : H.IsSeifertClass w z φ)
    (hφ' : H.IsSeifertClass w z φ') :
    ∃! ψ : H.CurveHomology →+ ℤ, φ' = φ + ψ.comp (KnotCurveHomology.toCurveHomology H w z) := by
  -- `φ' - φ` vanishes on the meridian, which spans the kernel of `toCurveHomology`
  have hker (a : H.KnotCurveHomology w z) (ha : KnotCurveHomology.toCurveHomology H w z a = 0) :
      (φ' - φ) a = 0 := by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (KnotCurveHomology.ker_toCurveHomology ▸ AddMonoidHom.mem_ker.mpr ha)
    simp [hφ.apply_zsmul_knotMeridian, hφ'.apply_zsmul_knotMeridian]
  have hsurj := KnotCurveHomology.toCurveHomology_surjective (H := H) (w := w) (z := z)
  refine ⟨CurveHomology.lift H ((φ' - φ).comp (KnotCurveHomology.mk H w z)) fun c hc =>
    hker _ (by simpa using (CurveHomology.mk_eq_zero_iff H).mpr hc), ?_, fun ψ hψ => ?_⟩
  · ext c
    simp
  · refine (AddMonoidHom.cancel_right hsurj).mp ?_
    ext c
    simp [hψ]

/-- **The change-of-choice law.** The Alexander gradings normalized by two Seifert classes differ
by a homomorphism `ψ : CurveHomology →+ ℤ` evaluated on the class `ε(x, y)` of the closed
diagram: `φ'(ε(x, y)) = φ(ε(x, y)) + ψ(ε(x, y))`. In particular they agree on generators in the
same spin^c structure. -/
theorem exists_forall_apply_knotEpsilon_eq_add (hφ : H.IsSeifertClass w z φ)
    (hφ' : H.IsSeifertClass w z φ') :
    ∃ ψ : H.CurveHomology →+ ℤ, ∀ x y : H.Generator,
      φ' (H.knotEpsilon w z x y) = φ (H.knotEpsilon w z x y) + ψ (H.epsilon x y) := by
  obtain ⟨ψ, rfl, -⟩ := hφ.existsUnique_eq_add_comp_toCurveHomology hφ'
  exact ⟨ψ, fun x y => by simp⟩

/-- When `CurveHomology` is torsion, as for a diagram of a rational homology sphere, a knot has at
most one Seifert class. -/
theorem eq_of_isAddTorsion (hφ : H.IsSeifertClass w z φ) (hφ' : H.IsSeifertClass w z φ')
    (hY : IsAddTorsion H.CurveHomology) : φ = φ' := by
  obtain ⟨ψ, rfl, -⟩ := hφ.existsUnique_eq_add_comp_toCurveHomology hφ'
  have hψ : ψ = 0 := AddMonoidHom.ext fun c =>
    (isOfFinAddOrder_iff_eq_zero _).mp (ψ.isOfFinAddOrder (hY c))
  simp [hψ]

end IsSeifertClass

/-! ### Existence -/

/-- **Existence of a Seifert class.** When `CurveHomology` is a projective `ℤ`-module, as for a
diagram of a knot in `S³`, a Seifert class exists exactly when the meridian has infinite order:
a section of `toCurveHomology` splits off the meridian. -/
theorem exists_isSeifertClass_iff [Module.Projective ℤ H.CurveHomology] :
    (∃ φ, H.IsSeifertClass w z φ) ↔ ¬IsOfFinAddOrder (H.knotMeridian w z) := by
  refine ⟨fun ⟨φ, hφ⟩ => hφ.not_isOfFinAddOrder_knotMeridian, fun hμ => ?_⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (KnotCurveHomology.toCurveHomology H w z).toIntLinearMap LinearMap.id
    (KnotCurveHomology.toCurveHomology_surjective (H := H) (w := w) (z := z))
  have hes (c : H.CurveHomology) : KnotCurveHomology.toCurveHomology H w z (s c) = c :=
    LinearMap.congr_fun hs c
  -- `a - s (toCurveHomology a)` lies in the kernel of `toCurveHomology`, the multiples of `μ`
  let p : H.KnotCurveHomology w z →+ H.KnotCurveHomology w z :=
    AddMonoidHom.id _ - s.toAddMonoidHom.comp (KnotCurveHomology.toCurveHomology H w z)
  have hp (a : H.KnotCurveHomology w z) : p a ∈ (zmultiplesHom _ (H.knotMeridian w z)).range := by
    rw [AddSubgroup.range_zmultiplesHom, ← KnotCurveHomology.ker_toCurveHomology,
      AddMonoidHom.mem_ker]
    simp [p, hes]
  have hinj : Function.Injective (zmultiplesHom _ (H.knotMeridian w z)) :=
    injective_zsmul_iff_not_isOfFinAddOrder.mpr hμ
  refine ⟨(AddMonoidHom.ofInjective hinj).symm.toAddMonoidHom.comp (p.codRestrict _ hp), ?_⟩
  rw [isSeifertClass_iff, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [AddMonoidHom.codRestrict_apply, AddMonoidHom.ofInjective_apply]
  simp [p]

/-- When `CurveHomology` is a projective `ℤ`-module, a Seifert class exists exactly when `w` and
`z` lie in different regions and the periodic Alexander values vanish. -/
theorem exists_isSeifertClass_iff_periodicAlexanderValues_eq_bot
    [Module.Projective ℤ H.CurveHomology] :
    (∃ φ, H.IsSeifertClass w z φ) ↔
      H.basepoint w ≠ H.basepoint z ∧ H.periodicAlexanderValues w z = ⊥ := by
  refine ⟨fun ⟨_, hφ⟩ => ⟨hφ.basepoint_ne, hφ.periodicAlexanderValues_eq_bot⟩, fun ⟨hwz, hA⟩ => ?_⟩
  rw [exists_isSeifertClass_iff, isOfFinAddOrder_knotMeridian_iff hwz, not_not]
  exact hA

end HeegaardRegionSystem

end TauCeti
