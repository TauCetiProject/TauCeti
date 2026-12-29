/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.Curves.Degree.Power
public import TauCeti.AlgebraicGeometry.LineBundle.GenusZero.Basic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Line bundles on the projective line

Over any nontrivial commutative ring the twists `𝒪(m)` are pairwise non-isomorphic.
The proof reduces a putative isomorphism to the residue field of a maximal ideal.

Degree identifies `Pic(ℙ¹_k)` with `ℤ`, and its inverse sends `n` to the class of `𝒪(n)`.
Consequently every line bundle on `ℙ¹_k` is isomorphic to exactly one twisting sheaf.
In particular, a rational point defines the class of `𝒪(1)`, not the trivial class, and
the abstract degree-zero Picard group is trivial.
A scheme identified with the projective line over `κ` is a scheme over `κ` through that
identification (`projectiveLine.overOfIso`), and its ring of global functions is isomorphic to `κ`
(`projectiveLine.nonempty_ringEquiv_globalSections`).

The Picard group computation applies over arbitrary fields, including imperfect fields.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Proposition 6.17 and Chapter III,
  Theorem 5.1.
-/

public section

open CategoryTheory AlgebraicGeometry Order

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

section TwistingClass

variable (R : Type u) [CommRing R]

local notation "ℒ" m => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) m) inferInstance :
    InvertibleSheaf (projectiveLine R))

/-- The line-bundle class of the degree `n` twisting sheaf on the projective line. -/
def twistingSheafClass (n : ℤ) : LineBundleClass (projectiveLine R) :=
  LineBundleClass.mk (ℒ n)

/-- The twisting class is the class of the projective-line twisting sheaf. -/
theorem twistingSheafClass_eq_mk (n : ℤ) : twistingSheafClass R n = LineBundleClass.mk (ℒ n) := by
  unfold twistingSheafClass
  rfl

/-- The line-bundle class of the twist is preserved by extension of scalars. -/
@[simp]
theorem pullback_twistingSheafClass_baseChangeProjection
    (S : Type u) [CommRing S] [Algebra R S] (n : ℤ) :
    LineBundleClass.pullback (baseChangeProjection R S) (twistingSheafClass R n) =
      twistingSheafClass S n := by
  simp only [twistingSheafClass_eq_mk, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨pullbackBaseChangeProjectionTwistingSheafIso R S n⟩

/-- In the Picard group of the projective line, the class of `𝒪(m)` is the `m`th power
of the class of `𝒪(1)`. -/
theorem lineBundleClass_twistingSheaf_eq_zpow (m : ℤ) :
    LineBundleClass.mk (ℒ m) = LineBundleClass.mk (ℒ 1) ^ m :=
  Proj.lineBundleClass_twistingSheaf_eq_zpow
    (fun i : ULift.{u} (Fin 2) ↦ coord R i.down) (fun i ↦ coord_mem R i.down)
    (by simpa only [iSup_ulift] using iSup_basicOpen_coord_eq_top R) m

/-- The degree-zero twisting sheaf represents the identity in the Picard group. -/
@[simp] theorem twistingSheafClass_zero : twistingSheafClass R 0 = 1 := by
  rw [twistingSheafClass_eq_mk, lineBundleClass_twistingSheaf_eq_zpow, zpow_zero]

end TwistingClass

variable (k : Type u) [Field k]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "ℒ" => fun n : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 n) inferInstance :
    InvertibleSheaf (projectiveLine k))

local instance : IsNoetherian (projectiveLine k) :=
  isNoetherian_of_finiteType (projectiveLine k ↘ Spec (.of k))

local instance : Fact (∀ x : projectiveLine k, coheight x ≤ 1) :=
  ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩

/-- Degree classifies line bundles on the projective line over any field. -/
private theorem eulerDegree_injective :
    Function.Injective (LineBundleClass.eulerDegree k :
      LineBundleClass (projectiveLine k) → ℤ) :=
  LineBundleClass.eulerDegree_injective_of_genus_eq_zero
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (genus_eq_zero k)

/-- The global functions on the projective line over a field `k` form a one-dimensional
`k`-vector space: `dim_k H⁰(ℙ¹_k, 𝒪) = 1`. -/
theorem finrank_cohomology_zero_trivial :
    Module.finrank k
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectiveLine k)).obj 0) = 1 :=
  (cohomologyZeroTrivialLinearEquiv k).finrank_eq.trans (Module.finrank_self k)

/-- The degree of `𝒪(1)` on the projective line is one. -/
private theorem eulerDegree_twistingSheaf_one : InvertibleSheaf.eulerDegree k (ℒ 1) = 1 := by
  have : Subsingleton (Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒜 1) 1) :=
    (Pi.basisFun k (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by norm_num) (by decide)
  simp only [InvertibleSheaf.eulerDegree_eq_finrank_sub,
    finrank_cohomology_zero_twistingSheaf, Module.finrank_zero_of_subsingleton,
    finrank_cohomology_zero_trivial]
  norm_num

/-- Every twisting sheaf `𝒪(n)` on the projective line has degree `n`, for `n : ℤ`. -/
@[simp]
theorem eulerDegree_twistingSheaf (n : ℤ) : InvertibleSheaf.eulerDegree k (ℒ n) = n := by
  have := relativeDimensionLE_of_forall_coheight_le_of_field (projectiveLine k ↘ Spec (.of k))
    (Scheme.IsCurveOver.coheight_le_one (k := k))
  rw [← LineBundleClass.eulerDegree_mk, lineBundleClass_twistingSheaf_eq_zpow k n,
    LineBundleClass.eulerDegree_zpow_of_isIntegral k,
    LineBundleClass.eulerDegree_mk, eulerDegree_twistingSheaf_one, mul_one]

/-- The degree of the projective-line twisting class equals the twist index. -/
@[simp]
theorem eulerDegree_twistingSheafClass (n : ℤ) :
    LineBundleClass.eulerDegree k (twistingSheafClass k n) = n := by
  rw [twistingSheafClass_eq_mk, LineBundleClass.eulerDegree_mk, eulerDegree_twistingSheaf]

/-- **`Pic(ℙ¹_k) ≃ ℤ`**, via degree; tensor product is written additively on the source.
The inverse sends an integer `n` to the class of the twisting sheaf `𝒪(n)`. -/
def picardDegreeEquiv : Additive (LineBundleClass (projectiveLine k)) ≃+ ℤ :=
  LineBundleClass.picardDegreeEquivOfGenusZero
    (genus_eq_zero k)
    (LineBundleClass.mk (ℒ 1)) (by
      simpa only [LineBundleClass.eulerDegree_mk] using eulerDegree_twistingSheaf_one k)

/-- The Picard-group identification with `ℤ` evaluates to the Euler-characteristic degree. -/
@[simp]
lemma picardDegreeEquiv_apply (a : Additive (LineBundleClass (projectiveLine k))) :
    picardDegreeEquiv k a = LineBundleClass.eulerDegree k a.toMul :=
  LineBundleClass.picardDegreeEquivOfGenusZero_apply _ _ _ a

/-- The inverse Picard-group identification sends `n` to `[𝒪(n)]`. -/
@[simp]
lemma picardDegreeEquiv_symm_apply (n : ℤ) :
    (picardDegreeEquiv k).symm n = Additive.ofMul (LineBundleClass.mk (ℒ n)) := by
  apply (picardDegreeEquiv k).injective
  simp

/-- A line bundle on the projective line is isomorphic to `𝒪(n)` exactly when its degree is `n`.
Thus the integer in the twisting-sheaf classification is unique. -/
@[simp]
theorem nonempty_iso_twistingSheaf_iff (L : InvertibleSheaf (projectiveLine k)) (n : ℤ) :
    Nonempty (L.obj ≅ Proj.twistingSheaf 𝒜 n) ↔ L.eulerDegree k = n := by
  rw [← LineBundleClass.mk_eq_mk_iff (L := L) (K := ℒ n)]
  exact (eulerDegree_injective k).eq_iff.symm.trans (by simp)

/-- The line-bundle class of every rational point of the projective line is `[𝒪(1)]`. -/
theorem toLineBundleClass_ofPoint_eq_twistingSheaf_one
    (x : CodimensionOnePoint (projectiveLine k))
    (hx : (projectiveLine k ↘ Spec (.of k)).residueDegree x = 1) :
    SchemeWeilDivisor.toLineBundleClass
        (Scheme.IsCurveOver.coheight_le_one (k := k)) (WeilDivisor.ofPoint x) =
      LineBundleClass.mk (ℒ 1) := by
  apply eulerDegree_injective k
  simp [hx]

/-- The abstract degree-zero Picard group of the projective line is trivial. -/
@[simp]
theorem picZero_eq_bot : LineBundleClass.picZero k (projectiveLine k) = ⊥ :=
  LineBundleClass.picZero_eq_bot_of_genus_eq_zero
    (genus_eq_zero k)

section OverOfIso

variable {Y : Scheme.{u}} {κ : Type u} [Field κ]

/-- A scheme `Y` identified with `ℙ¹_κ` by `e : ℙ¹_κ ≅ Y` is a scheme over `κ` through `e`. -/
abbrev overOfIso (e : projectiveLine κ ≅ Y) : Y.Over (Spec (.of κ)) :=
  ⟨e.inv ≫ (projectiveLine κ ↘ Spec (.of κ))⟩

/-- For the `κ`-scheme structure `overOfIso e` transported along `e`, the isomorphism `e` is a
morphism over `κ`. -/
theorem isOver_hom_of_iso (e : projectiveLine κ ≅ Y) :
    letI := overOfIso e
    e.hom.IsOver (Spec (.of κ)) :=
  letI := overOfIso e
  ⟨e.hom_inv_id_assoc _⟩

/-- The ring of global functions on a scheme isomorphic to `ℙ¹_R` is isomorphic to `R`. -/
theorem nonempty_ringEquiv_globalSections {R : Type u} [CommRing R] (e : projectiveLine R ≅ Y) :
    Nonempty (R ≃+* Γ(Y, ⊤)) :=
  ⟨(RingEquiv.ofBijective _ (bijective_baseRingToGlobalSections R)).trans
    (Scheme.Γ.mapIso e.symm.op).commRingCatIsoToRingEquiv⟩

end OverOfIso

section Coefficients

open Scheme.Modules

variable (R : Type u) [CommRing R]

local notation "O" m => Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) m

/-- Over a nontrivial ring, the twists `𝒪(m)` and `𝒪(d)` are isomorphic exactly when
`m = d`. -/
@[simp]
theorem nonempty_iso_twistingSheaf_iff_eq [Nontrivial R] (m d : ℤ) :
    Nonempty ((O m) ≅ (O d)) ↔ m = d := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨I, hI⟩ := Ideal.exists_maximal R
    let k := R ⧸ I
    let _ : Field k := Ideal.Quotient.field I
    obtain ⟨e⟩ := h
    let em := pullbackBaseChangeProjectionTwistingSheafIso R k m
    let ed := pullbackBaseChangeProjectionTwistingSheafIso R k d
    let e' := em.symm ≪≫
      (pullback (baseChangeProjection R k)).mapIso e ≪≫
      ed
    let M : InvertibleSheaf (projectiveLine k) :=
      ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) m, inferInstance⟩
    have he := (nonempty_iso_twistingSheaf_iff k M d).mp ⟨e'⟩
    exact (eulerDegree_twistingSheaf k m).symm.trans he
  · rintro rfl
    exact ⟨Iso.refl _⟩

end Coefficients

end

end TauCeti.AlgebraicGeometry.projectiveLine
