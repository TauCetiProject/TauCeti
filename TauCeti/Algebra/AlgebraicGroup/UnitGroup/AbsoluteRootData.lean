/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.AbsoluteRootData
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.InnerForm
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.MaximalTorus
import TauCeti.Algebra.Algebra.Subalgebra.Separable
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Transport
import TauCeti.Algebra.CentralSimple.MaximalSubfield.Separable
import TauCeti.RingTheory.Etale.Field

/-!
# The absolute root datum of the unit group of a central simple algebra

Let `A` be a central simple algebra of degree `n` over a field `k`. Over an algebraic closure its
unit group `GL₁(A)` is isomorphic to `GLₙ`, and it is an inner twist of `GLₙ`. Hence the absolute
Galois group acts trivially on the based root datum of `GL₁(A)`, for every choice of a maximal torus
and of a base, although the torus is usually not split.

Every étale subalgebra of `A` which is its own centralizer gives an absolute root datum of `GL₁(A)`,
and its root datum is that of `GLₙ`. In a central division algebra there are such subalgebras: the
separable maximal subfields.

## Main results

* `TauCeti.UnitGroup.exists_isInnerTwist_generalLinear`: `GL₁(A)` is an inner twist of `GLₙ`.
* `TauCeti.UnitGroup.galoisAction_eq_one`: the Galois action on the based root datum is trivial.
* `TauCeti.UnitGroup.exists_absoluteRootData_torus_eq`: the absolute root datum for the maximal
  torus given by an étale subalgebra.
* `TauCeti.UnitGroup.exists_absoluteRootData_of_divisionRing`: a central division algebra has an
  absolute root datum with the root datum of `GLₙ`.

## References

* A. Borel, *Automorphic L-functions*, §§1–2.
* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), §2.3.
-/

public section

open CategoryTheory TauCeti.GaloisPoints

namespace TauCeti.UnitGroup

universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
  [Algebra.IsCentral k A] [IsSimpleRing A] {n : ℕ}

/-- **The unit group of a central simple algebra `A` of degree `n` is an inner twist of `GLₙ`**,
through an isomorphism over an algebraic closure. -/
theorem exists_isInnerTwist_generalLinear (hn : Algebra.deg k A = n) :
    ∃ e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) (coordinateHopfAlgebra k A) ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) (GeneralLinear.coordinateHopfAlgebra k n),
      IsInnerTwist e := by
  subst hn
  obtain ⟨e, he⟩ := exists_iso_generalLinear_of_isSplittingField
    (Algebra.isSplittingField_of_isSepClosed k A (AlgebraicClosure k))
  exact ⟨e, isInnerTwist_iff.mpr he⟩

/-- **The absolute Galois group acts trivially on the based root datum of `GL₁(A)`**, for a central
simple algebra `A` and every absolute root datum of its unit group. -/
@[simp]
theorem galoisAction_eq_one {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData (.of k (coordinateHopfAlgebra k A)) ι X Y) : D.galoisAction = 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Algebra.deg_pos k A).ne'
  obtain ⟨e, he⟩ := exists_isInnerTwist_generalLinear hn
  rw [← (GeneralLinear.absoluteRootData k n).autCongr_comparison_comp_galoisAction D he,
    GeneralLinear.galoisAction_absoluteRootData, MonoidHom.comp_one]

/-- The based Galois action is trivial for every absolute root datum of `GL₁(A)`. -/
@[simp]
theorem basedGaloisAction_eq_one {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData (.of k (coordinateHopfAlgebra k A)) ι X Y) : D.basedGaloisAction = 1 :=
  D.basedGaloisAction_eq_one_iff.mpr (galoisAction_eq_one D)

/-- **The absolute root datum of `GL₁(A)` for the torus of an étale subalgebra.** Let `A` be a
central simple algebra of degree `n + 1` over a field, and let `f` be an injective homomorphism from
an étale commutative algebra `E` to `A` whose range is its own centralizer. Then the torus of the
units of `E` belongs to an absolute root datum of `GL₁(A)` with the root datum of `GL_{n+1}`. By
`TauCeti.UnitGroup.galoisAction_eq_one` the absolute Galois group acts trivially. -/
theorem exists_absoluteRootData_torus_eq (hn : Algebra.deg k A = n + 1) {E : Type u} [CommRing E]
    [Algebra k E] [Module.Finite k E] [Algebra.Etale k E] {f : E →ₐ[k] A}
    (hf : Function.Injective f) (hc : Subalgebra.centralizer k (Set.range f) = f.range) :
    ∃ D : AbsoluteRootData (.of k (coordinateHopfAlgebra k A))
        (GeneralLinear.DiagonalRootIndex.{u} (n + 1)) (ULift.{u} (Fin (n + 1)) →₀ ℤ)
        (ULift.{u} (Fin (n + 1)) → ℤ),
      D.torus = .kerOfSurjective (map f).hom (map_surjective hf) ∧
        D.rootDatum = GeneralLinear.diagonalRootDatum (n + 1) := by
  obtain ⟨e, -⟩ := exists_isInnerTwist_generalLinear hn
  simpa using (GeneralLinear.absoluteRootData k n).exists_torus_eq_rootDatum_eq
    (isMaximalTorus_baseChangeHopfIdeal_kerOfSurjective_map hf hc (AlgebraicClosure k)) e

open scoped IsMulCommutative in
/-- **The unit group of a central division algebra `D` of degree `n + 1` has an absolute root datum
with the root datum of `GL_{n+1}`**. The torus is the unit group of a separable maximal
subfield. -/
theorem exists_absoluteRootData_of_divisionRing {D : Type u} [DivisionRing D] [Algebra k D]
    [Module.Finite k D] [Algebra.IsCentral k D] (hn : Algebra.deg k D = n + 1) :
    ∃ P : AbsoluteRootData (.of k (coordinateHopfAlgebra k D))
        (GeneralLinear.DiagonalRootIndex.{u} (n + 1)) (ULift.{u} (Fin (n + 1)) →₀ ℤ)
        (ULift.{u} (Fin (n + 1)) → ℤ),
      P.rootDatum = GeneralLinear.diagonalRootDatum (n + 1) := by
  obtain ⟨L, hcomm, hsep, hmax⟩ := exists_isMulCommutative_isSeparable_forall_finrank_le k D
  let := hcomm
  let := hsep
  let : Field L := (IsField.of_isDomain_of_finite k L).toField
  have := Algebra.Etale.of_isSeparable k L
  obtain ⟨P, -, hP⟩ := exists_absoluteRootData_torus_eq hn (f := L.val) Subtype.val_injective (by
    simpa [L.range_val] using
      L.centralizer_eq_self_of_isSeparable_forall_finrank_le fun M _ ↦ hmax M)
  exact ⟨P, hP⟩

end TauCeti.UnitGroup
