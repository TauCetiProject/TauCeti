/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Transitive
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.LinearAlgebra.Unimodular
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Projective space as a homogeneous space of `GL`

Over a field `k`, the rational points of `GL_N` act transitively on the nonzero vectors of the
standard representation `kᴺ`. Over an algebraically closed field the projective orbit scheme of
every line `[w]` is therefore the whole projective space `P(kᴺ)`, and it represents the
homogeneous quotient of `GL_N` by the scheme-theoretic stabilizer of `k ∙ w`.

For the first standard basis vector `e₀` of `k^(n+2)`, this stabilizer is the maximal standard
parabolic `P_J` of `GL_(n+2)` whose Levi label `J = {0}ᶜ` omits only the first simple reflection:
the standard partial flag with the single dimension `1` is the line `k e₀`. So
`GL_(n+2)/P_({0}ᶜ)` is represented by the projective space `ℙ^(n+1)` of lines in `k^(n+2)`, and is
proper over `k`.

For `GL₂` the label `{0}ᶜ` is empty and `P_∅` is the upper-triangular Borel subgroup `B`. Thus
`GL₂/B` is the projective line, and the characterization of parabolic subgroups by properness
holds for `GL₂` with no remaining hypothesis: a smooth closed subgroup `H` of `GL₂` has proper
homogeneous quotient `GL₂/H` exactly when `H` is parabolic. In characteristic zero the smoothness
hypothesis is not needed.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `exists_basePointsRepresentation_eq`: the rational points of `GL_N` carry every nonzero vector
  of `kᴺ` to every other.
* `isIso_projectiveOrbitι`, `isProper_projectiveOrbitToSpec`: the orbit scheme of every line of
  `kᴺ` is all of `P(kᴺ)`, hence proper.
* `stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal`: the stabilizer of the
  line `k e₀` of `k^(n+2)` is the standard parabolic `P_({0}ᶜ)`.
* `standardWeightQuotientIsoProjectiveOrbitPoints`: `GL_(n+2)/P_({0}ᶜ)` is
  represented by the orbit scheme of `[e₀]`, which is all of `ℙ^(n+1)`.
* `isProper_projectiveOrbitToSpec_of_le_weightParabolicDefiningHopfIdeal`: `GL_(n+2)/H` is proper
  for every closed subgroup `H ⊇ P_({0}ᶜ)`.
* `UpperTriangular.stabilizerHopfIdeal_span_single_eq_definingHopfIdeal`: the upper-triangular
  subgroup of `GL₂` is the stabilizer of the line `k e₀`.
* `UpperTriangular.fppfHomogeneousQuotientIsoProjectiveOrbitPoints`: `GL₂/B` is represented by
  the projective line.
* `UpperTriangular.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed` and its
  characteristic-zero form: a smooth closed subgroup of `GL₂` has proper homogeneous quotient
  exactly when it is parabolic.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16 and Example 17.19.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3 and §30.1.
-/

public section

open CategoryTheory AlgebraicGeometry Module

namespace TauCeti.GeneralLinear

universe u

attribute [local instance] standardComodule

section Field

variable (k : Type u) [Field k]

/-- **`GL_N` acts transitively on nonzero vectors.** For nonzero vectors `w` and `v` of `kᴺ`,
some rational point of `GL_N` carries `w` to `v`. -/
theorem exists_basePointsRepresentation_eq {N : ℕ} {w v : Fin N → k} (hw : w ≠ 0)
    (hv : v ≠ 0) :
    ∃ g : WithConv (coordinateHopfAlgebra k N →ₐ[k] k),
      Comodule.basePointsRepresentation (Fin N → k) g w = v := by
  obtain ⟨g, hg⟩ := TauCeti.exists_smul_eq_of_ne_zero hw hv
  refine ⟨generalLinearToPoint (R := k) N g, ?_⟩
  rw [basePointsRepresentation_eq_mulVec, pointToGeneralLinear_generalLinearToPoint, ← hg,
    Units.smul_def, Matrix.smul_eq_mulVec]

variable {n : ℕ}

/-- **The line `k e₀` has stabilizer `P_({0}ᶜ)`.** The scheme-theoretic stabilizer of the line
spanned by the first standard basis vector of `k^(n+2)` is the maximal standard parabolic of
`GL_(n+2)` whose Levi label omits only the first simple reflection. -/
theorem stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal :
    (k ∙ (Pi.single 0 1 : Fin (n + 2) → k)).stabilizerHopfIdeal
        (coordinateHopfAlgebra k (n + 2)) =
      weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1)))) := by
  rw [weightParabolicDefiningHopfIdeal_standardWeight_compl_singleton]
  congr 1
  rw [show ((0 : Fin (n + 1)).succ.castSucc : Fin (n + 3)) = (0 : Fin (n + 2)).succ from rfl,
    Basis.flag_succ, Fin.castSucc_zero, Basis.flag_zero, sup_bot_eq, Pi.basisFun_apply]

/-- **The upper-triangular subgroup of `GL₂` is the stabilizer of a line.** The upper-triangular
subgroup `B` of `GL₂` is the scheme-theoretic stabilizer of the line `k e₀` of the standard
representation `k²`. -/
theorem UpperTriangular.stabilizerHopfIdeal_span_single_eq_definingHopfIdeal :
    (k ∙ (Pi.single 0 1 : Fin 2 → k)).stabilizerHopfIdeal
        (GeneralLinear.coordinateHopfAlgebra k 2) =
      UpperTriangular.definingHopfIdeal k 2 := by
  rw [stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal,
    ← weightParabolicDefiningHopfIdeal_standardWeight_empty]
  congr 2

end Field

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k]

section Transitive

variable {N : ℕ} (w : Fin N → k) (hw : IsUnimodular k w)

omit [IsAlgClosed k] in
include hw in
/-- The rational points of `GL_N` carry the line `k ∙ w` onto every line of `kᴺ`. -/
private theorem forall_exists_span_eq (v : Fin N → k) (hv : v ≠ 0) :
    ∃ g : WithConv (coordinateHopfAlgebra k N →ₐ[k] k),
      k ∙ Comodule.basePointsRepresentation (Fin N → k) g w = k ∙ v := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := isUnimodular_iff.mp hw
    simp at hf
  obtain ⟨g, hg⟩ := exists_basePointsRepresentation_eq k hw0 hv
  exact ⟨g, by rw [hg]⟩

/-- **The projective orbit of any line of `kᴺ` under `GL_N` is the whole projective space.**
Over an algebraically closed field, the inclusion of the orbit scheme of `[w]` into `P(kᴺ)` is
an isomorphism. -/
theorem isIso_projectiveOrbitι :
    IsIso (Comodule.projectiveOrbitι (H := coordinateHopfAlgebra k N) w hw) :=
  Comodule.isIso_projectiveOrbitι_of_forall_exists_span_eq _ _ (forall_exists_span_eq w hw)

/-- The orbit scheme of every line of `kᴺ` under `GL_N` is proper over `k`. -/
theorem isProper_projectiveOrbitToSpec :
    IsProper (Comodule.projectiveOrbitToSpec (H := coordinateHopfAlgebra k N) w hw) :=
  Comodule.isProper_projectiveOrbitToSpec_of_forall_exists_span_eq _ _
    (forall_exists_span_eq w hw)

end Transitive

variable {n : ℕ}

variable (k n) in
/-- **`GL_(n+2)/P_({0}ᶜ)` is represented by projective space.** Over an algebraically closed
field, the fppf homogeneous quotient of `GL_(n+2)` by the maximal standard parabolic omitting the
first simple reflection is isomorphic to the sheaf of points of the projective orbit scheme of
`[e₀]`, which is all of `ℙ^(n+1) = P(k^(n+2))` by `isIso_projectiveOrbitι`. -/
noncomputable def standardWeightQuotientIsoProjectiveOrbitPoints :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra k (n + 2))
        (weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1))))) ≅
      Comodule.projectiveOrbitPointsSheaf (H := coordinateHopfAlgebra k (n + 2))
        (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) :=
  let _ : IsReduced (coordinateHopfAlgebra k (n + 2)) := isReduced_of_smooth k _
  Comodule.fppfHomogeneousQuotientIsoProjectiveOrbitPoints _ _ _ fun A g h ↦ by
    rw [← stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal]
    exact Comodule.coset_stabilizerHopfIdeal_span_singleton_eq_iff_exists_units_matrixCoefficient
      _ (IsUnit.isUnimodular_pi (i := 0) isUnit_one) A g h

variable (k n) in
/-- The representing isomorphism of `GL_(n+2)/P_({0}ᶜ)` restricts to the orbit map of `[e₀]`
along the projection `GL_(n+2) ⟶ GL_(n+2)/P_({0}ᶜ)`. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_standardWeightQuotientIsoProjectiveOrbitPoints_hom :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (coordinateHopfAlgebra k (n + 2))
        (weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1))))) ≫
        (standardWeightQuotientIsoProjectiveOrbitPoints k n).hom.hom =
      Comodule.toProjectiveOrbitPoints (H := coordinateHopfAlgebra k (n + 2))
        (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) := by
  let _ : IsReduced (coordinateHopfAlgebra k (n + 2)) := isReduced_of_smooth k _
  simp [standardWeightQuotientIsoProjectiveOrbitPoints]

section Overgroup

variable {M : Type u} [AddCommGroup M] [Module k M]
  [Comodule k (coordinateHopfAlgebra k (n + 2)) M] [Module.Finite k M]

/-- **Quotients of `GL_(n+2)` by overgroups of `P_({0}ᶜ)` are proper.** Over an algebraically
closed field, if the closed subgroup `H` cut out by `I` contains the maximal standard parabolic
omitting the first simple reflection, every projective orbit scheme representing `GL_(n+2)/H` is
proper over `k`. -/
theorem isProper_projectiveOrbitToSpec_of_le_weightParabolicDefiningHopfIdeal
    {I : HopfIdeal k (coordinateHopfAlgebra k (n + 2))}
    (hI : I ≤ weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1)))))
    {m : M} {hm : IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra k (n + 2)) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := coordinateHopfAlgebra k (n + 2)) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := coordinateHopfAlgebra k (n + 2)) m hm) := by
  let _ : IsReduced (coordinateHopfAlgebra k (n + 2)) := isReduced_of_smooth k _
  exact Comodule.isProper_projectiveOrbitToSpec_of_le_stabilizerHopfIdeal_of_forall_exists_span_eq
    _ (IsUnit.isUnimodular_pi (i := 0) isUnit_one)
    (forall_exists_span_eq _ (IsUnit.isUnimodular_pi (i := 0) isUnit_one))
    (hI.trans (stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal k).ge) e

end Overgroup

namespace UpperTriangular

variable (k) in
/-- **`GL₂/B` is the projective line.** Over an algebraically closed field, the fppf homogeneous
quotient of `GL₂` by its upper-triangular subgroup is isomorphic to the sheaf of points of the
projective orbit scheme of `[e₀]`, which is all of `ℙ¹ = P(k²)` by `isIso_projectiveOrbitι`. -/
noncomputable def fppfHomogeneousQuotientIsoProjectiveOrbitPoints :
    CommHopfAlgCat.fppfHomogeneousQuotient (GeneralLinear.coordinateHopfAlgebra k 2)
        (UpperTriangular.definingHopfIdeal k 2) ≅
      Comodule.projectiveOrbitPointsSheaf (H := GeneralLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) :=
  let _ : IsReduced (GeneralLinear.coordinateHopfAlgebra k 2) := isReduced_of_smooth k _
  Comodule.fppfHomogeneousQuotientIsoProjectiveOrbitPoints _ _ _ fun A g h ↦ by
    rw [← stabilizerHopfIdeal_span_single_eq_definingHopfIdeal]
    exact Comodule.coset_stabilizerHopfIdeal_span_singleton_eq_iff_exists_units_matrixCoefficient
      _ (IsUnit.isUnimodular_pi (i := 0) isUnit_one) A g h

variable (k) in
/-- The representing isomorphism of `GL₂/B` restricts to the orbit map of `[e₀]` along the
projection `GL₂ ⟶ GL₂/B`. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveOrbitPoints_hom :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (GeneralLinear.coordinateHopfAlgebra k 2)
        (UpperTriangular.definingHopfIdeal k 2) ≫
        (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k).hom.hom =
      Comodule.toProjectiveOrbitPoints (H := GeneralLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) := by
  let _ : IsReduced (GeneralLinear.coordinateHopfAlgebra k 2) := isReduced_of_smooth k _
  simp [fppfHomogeneousQuotientIsoProjectiveOrbitPoints]

variable {M : Type u} [AddCommGroup M] [Module k M]
  [Comodule k (GeneralLinear.coordinateHopfAlgebra k 2) M] [Module.Finite k M]

/-- **Proper is parabolic for `GL₂`.** Over an algebraically closed field, a smooth closed
subgroup `H` of `GL₂` has a proper homogeneous quotient `GL₂/H`, represented by a projective
orbit scheme, exactly when `H` is parabolic. -/
theorem isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed
    (I : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k 2))
    (hI : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k 2)) I).obj)
    {m : M} {hm : IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (GeneralLinear.coordinateHopfAlgebra k 2) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := GeneralLinear.coordinateHopfAlgebra k 2) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := GeneralLinear.coordinateHopfAlgebra k 2) m hm) ↔
      HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k 2)) I := by
  let _ : IsReduced (GeneralLinear.coordinateHopfAlgebra k 2) := isReduced_of_smooth k _
  have := isProper_projectiveOrbitToSpec (k := k) (Pi.single 0 1 : Fin 2 → k)
    (IsUnit.isUnimodular_pi (i := 0) isUnit_one)
  exact (isBorelOverAlgClosed_definingHopfIdeal k 2
    ).isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed
    (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k) I hI e

/-- **Proper is parabolic for `GL₂` in characteristic zero.** Over an algebraically closed field
of characteristic zero, a closed subgroup `H` of `GL₂` has a proper homogeneous quotient `GL₂/H`
exactly when it is parabolic. Cartier's theorem supplies the smoothness of `H`. -/
theorem isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_charZero [CharZero k]
    (I : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k 2))
    {m : M} {hm : IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (GeneralLinear.coordinateHopfAlgebra k 2) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := GeneralLinear.coordinateHopfAlgebra k 2) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := GeneralLinear.coordinateHopfAlgebra k 2) m hm) ↔
      HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k 2)) I :=
  isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed I
    (smoothCommHopfAlgProperty_of_charZero k _) e

end UpperTriangular

end AlgClosed

end TauCeti.GeneralLinear
