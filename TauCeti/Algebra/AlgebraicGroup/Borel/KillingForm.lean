/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Solvable.TraceForm
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# A Killing form criterion for dynamic Borel subgroups

Let `G` be a smooth connected affine group over an algebraically closed field, in any
characteristic, and let `λ` be a cocharacter of `G` with solvable centralizer `Z(λ)`. Then the
dynamic subgroup `P(λ)` is smooth, connected and solvable. It is a Borel subgroup as soon as, for
every weight `n < 0` of `λ` on `𝔤 = Lie G`, no nonzero vector of the weight space `𝔤_n` is
orthogonal to `𝔤_{-n}` for the Killing form.

Indeed let `B` be a smooth connected solvable subgroup containing `P(λ)`. Its Lie algebra is a sum
of weight spaces for `λ`. By the Lie--Kolchin theorem `Lie B` is orthogonal to the Lie algebra of
the unipotent subgroup `U(λ)`, which is the sum of the `𝔤_n` with `n > 0`. So `Lie B` contains no
nonzero vector of negative weight, hence `Lie B = Lie P(λ)` and `B = P(λ)`.

The hypothesis on the Killing form holds for every cocharacter of a reductive group in
characteristic zero. Unlike a description of `P(λ)` by roots, it is a condition on finitely many
pairings of finite modules, so it can be transported to almost all positive characteristics.

## Main results

* `TauCeti.HopfIdeal.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_of_killingForm`: the
  criterion.
* `TauCeti.reductiveCommHopfAlgProperty.separatingLeft_killingForm`: in a reductive group over a
  field of characteristic zero, no nonzero vector of a nonzero weight `n` of a cocharacter is
  orthogonal to the vectors of weight `-n`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §13.d and Chapter 17.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §§4.3 and 8.1.
-/

public section

open CategoryTheory Module TauCeti.Cocharacter

namespace TauCeti

universe u

/-- The weight space of weight `n` of a cocharacter `l` on the Lie algebra. -/
local notation "W(" l ", " n ")" => Derivation.adjointWeightSpace
  (BialgHom.comp (BialgEquiv.toBialgHom (AddMonoidAlgebra.toMultiplicativeBialgEquiv _ _ ℤ)) l)
  (Multiplicative.ofAdd n)

/-- **A Killing form criterion for Borel subgroups.** Let `G` be a smooth connected affine group
over an algebraically closed field and let `l` be a cocharacter of `G` with solvable centralizer. If
no nonzero vector of negative weight `n` in the Lie algebra is orthogonal, for the Killing form, to
all vectors of weight `-n`, then the dynamic subgroup `P(l)` is a Borel subgroup. -/
theorem HopfIdeal.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_of_killingForm
    {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] (l : H →ₐc[k] LaurentPolynomial k)
    (hl : geometricallySolvablePointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)).obj)
    (hκ : ∀ n : ℤ, n < 0 → ((killingForm k (Dual k (Bialgebra.CotangentSpace k H))).domRestrict₁₂
      W(l, n) W(l, -n)).SeparatingLeft) :
    IsBorelOverAlgClosed k H (parabolicDefiningHopfIdeal l) := by
  refine (isBorelOverAlgClosed_iff ..).mpr ⟨inferInstance,
    isBorelCandidate_parabolicDefiningHopfIdeal l hl, fun J hJ hJP ↦ ?_⟩
  have : Algebra.Smooth k (H ⧸ J.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hJ.smooth
  have : IsReduced (H ⧸ J.toIdeal) := isReduced_of_smooth k _
  have hU := ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
    (BialgHom.smoothUnipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l)).2
  have hJU := hJP.trans (BialgHom.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l)
  refine (eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected (K := H.obj)
    hJ.geometricallyConnected hJP ?_).ge
  -- `Lie J` is the sum of its weight spaces, and the ones of negative weight vanish.
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
    lieSubalgebra_toSubmodule_eq_iSup_inf_adjointWeightSpace J
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l) fun x hx ↦ ?_,
    BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule]
  · refine iSup_le fun α ↦ ?_
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective α
    rcases le_or_gt 0 n with hn | hn
    · exact inf_le_right.trans (Submodule.map_mono
        (le_iSup₂_of_le (f := fun n (_ : 0 ≤ n) ↦ W(l, n)) n hn le_rfl))
    rintro _ ⟨hxJ, x, hx, rfl⟩
    have hx0 : x = 0 := congrArg Subtype.val <| hκ n hn ⟨x, hx⟩ fun ⟨y, hy⟩ ↦ by
      rw [LinearMap.domRestrict₁₂_apply]
      refine killingForm_eq_zero_of_mem_lieSubalgebra hJ.geometricallyConnected
        hJ.geometricallySolvable hU hJU hxJ ?_
      rw [← LieSubalgebra.mem_toSubmodule,
        BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule]
      exact Submodule.mem_map_of_mem
        (le_iSup₂_of_le (f := fun n (_ : 0 < n) ↦ W(l, n)) (-n) (by lia) le_rfl hy)
    simp [hx0]
  · have h0 : l x = 0 := l.parabolicDefiningHopfIdeal_le_ker (hJP hx)
    simp [h0]

/-- **Opposite weight spaces of a cocharacter pair without kernel.** In a reductive group over a
field of characteristic zero, let `n ≠ 0` and let `x` be a tangent vector of weight `n` for a
cocharacter. If `x` is orthogonal to all vectors of weight `-n` for the Killing form, then
`x = 0`. -/
theorem reductiveCommHopfAlgProperty.separatingLeft_killingForm
    {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (l : H →ₐc[k] LaurentPolynomial k) {n : ℤ} (hn : n ≠ 0) :
    ((killingForm k (Dual k (Bialgebra.CotangentSpace k H))).domRestrict₁₂
      W(l, n) W(l, -n)).SeparatingLeft := by
  rintro ⟨x, hx⟩ hxy
  have := hH.hasCentralRadical_dual_cotangentSpace
  have hW := l.adjointWeightSpace_cocharacter_eq_eigenspace
  refine Subtype.ext <| eq_zero_of_mem_eigenspace_ad_of_forall_killingForm_eq_zero ?_
    (Int.cast_ne_zero.mpr hn) (hW n ▸ hx) fun y hy ↦ hxy ⟨y, ?_⟩
  · -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
    let _ : DecidableEq (Multiplicative ℤ) := Classical.decEq _
    have h := (Derivation.isInternal_adjointWeightSpace
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l)).submodule_iSup_eq_top
    rw [eq_top_iff, ← h]
    refine iSup_le fun α ↦ ?_
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective α
    rw [hW m]
    exact le_iSup (fun c : k ↦ Module.End.eigenspace _ c) (m : k)
  · rw [hW (-n), Int.cast_neg]
    exact hy

end TauCeti
