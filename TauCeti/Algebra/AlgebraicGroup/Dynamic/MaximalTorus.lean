/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence

/-!
# Dynamic parabolic subgroups and maximal tori

Let `G` be an affine group of finite type over an algebraically closed field, let `λ` be a
cocharacter of `G` and let `T` be a maximal torus of `G` contained in the dynamic parabolic subgroup
`P(λ)`. The image of `λ` is a torus in `P(λ)`, so it lies in a maximal torus of `P(λ)`, and the
maximal tori of `P(λ)` are conjugate. So `λ` can be conjugated into `T` by a point of `P(λ)`, and
this does not change `P(λ)`.

## Main results

* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_parabolic_le_ker_conjCocharacter`: a cocharacter `λ`
  can be conjugated into every maximal torus of `G` contained in `P(λ)` by a point of `P(λ)`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 17.
-/

public section

open CategoryTheory TauCeti.Cocharacter

namespace TauCeti

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **Conjugating a cocharacter into a maximal torus.** Over an algebraically closed field, let `λ`
be a cocharacter of an affine group of finite type, and let `J` cut out a maximal torus contained in
the dynamic parabolic subgroup `P(λ)`. Then a rational point `p` of `P(λ)` conjugates `λ` into this
torus. By `BialgHom.parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic` the conjugate has
the same dynamic parabolic subgroup as `λ`. -/
theorem HopfIdeal.IsMaximalTorus.exists_mem_parabolic_le_ker_conjCocharacter [IsAlgClosed k]
    {J : HopfIdeal k H} (hJ : IsMaximalTorus k H.obj J) (l : H →ₐc[k] LaurentPolynomial k)
    (hl : parabolicDefiningHopfIdeal l ≤ J) :
    ∃ p ∈ parabolic k l, J ≤ HopfIdeal.ker (l.conjCocharacter p) := by
  let P := FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l)
  let mk := Bialgebra.Quotient.mkBialgHom (R := k) (parabolicDefiningHopfIdeal l).toIdeal
  -- The image of `l` is a torus in `P(l)`, so it lies in a maximal torus of `P(l)`.
  obtain ⟨M, hMl, hM⟩ := HopfIdeal.exists_isMaximalTorus_le P
    (HopfIdeal.torusCommHopfAlgProperty_quotient_ker
      (H := P) (CommHopfAlgCat.ofHom l.parabolicCocharacter))
  -- The maximal tori of `P(l)` are conjugate.
  obtain ⟨g, hg⟩ := hM.exists_conjugate_eq (hJ.map_of_le hl)
  refine ⟨mk.mapDomain g, ?_, fun x hx ↦ ?_⟩
  · rw [BialgHom.mapDomain_apply, Bialgebra.Quotient.mkBialgHom_toAlgHom]
    exact toConv_comp_mkₐ_mem_parabolic l g.ofConv
  · have h : mk x ∈ M.conjugate g := hg ▸ HopfIdeal.mem_map_of_mem _ hx
    have hconj : (l.parabolicCocharacter.conjCocharacter g).comp mk =
        l.conjCocharacter (mk.mapDomain g) := by
      rw [BialgHom.conjCocharacter_comp, BialgHom.parabolicCocharacter_comp_mkBialgHom]
    rw [HopfIdeal.mem_ker, ← hconj, BialgHom.comp_apply, BialgHom.conjCocharacter_apply]
    exact (HopfIdeal.mem_ker _).mp (hMl (HopfIdeal.mem_conjugate.mp h))

end TauCeti
