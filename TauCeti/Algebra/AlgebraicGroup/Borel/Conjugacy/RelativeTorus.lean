/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Relative
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.CommonKernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Normalizer
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence

/-!
# Conjugacy of maximal tori in a subgroup of points

Let `G` be an affine group of finite type over an algebraically closed field `k`, and let `S` be a
subgroup of `G(k)`. This file proves that the tori of `G` that are maximal among those with rational
points in `S` (`TauCeti.HopfIdeal.IsMaximalTorusIn`) are conjugate under `S`, and that such a torus
contains every torus with points in `S` that commutes with it. The subgroup `S` need not be closed:
two tori with points in `S` generate a closed connected subgroup of `G` whose points lie in `S`. If
both are maximal among the tori with points in `S`, they are maximal tori of that subgroup.

The main case is a centralizer. Let `ι : G(k) → L` be a homomorphism to a group and let `s` be a
subset of `L`, for example the image of a Langlands parameter in an L-group `L` of which `G(k)` is
the normal factor. Let `T` be a torus of `G` maximal among those whose image centralizes `s`, and
let `M` be the centralizer in `L` of the image of `T`, so that `s ⊆ M`. Then `T` is unique up to
conjugation by the points of `G` that centralize `s`, and so is `M`. If the image of a torus of `G`
centralizes `s` and its points commute with those of `T`, then `T` contains it. For a real
parameter, Adams and Vogan define a packet by means of the subgroup `M`. The results here show that
the choice of `T` does not matter.

Coordinate rings reverse arrows: a larger subgroup has a smaller Hopf ideal, and `I.conjugate g`
cuts out `g T g⁻¹` when `I` cuts out `T`.

## Main results

* `TauCeti.HopfIdeal.IsMaximalTorusIn.exists_mem_conjugate_eq`: the tori maximal among those with
  points in `S` are conjugate under `S`. `TauCeti.HopfIdeal.IsMaximalTorusIn` is moreover stable
  under this conjugation, by
  `TauCeti.HopfIdeal.IsMaximalTorusIn.isMaximalTorusIn_iff_exists_mem_eq_conjugate`.
* `TauCeti.HopfIdeal.IsMaximalTorusIn.le_of_le_centralizer`: such a torus contains each torus with
  points in `S` that commutes with it.
* `TauCeti.HopfIdeal.IsMaximalTorusIn.exists_mem_centralizer_conjugate_eq`: the maximal tori
  centralizing `s` are conjugate under the centralizer of `s`.
* `TauCeti.HopfIdeal.IsMaximalTorusIn.exists_conj_eq_and_conjugate_eq`: the pair of `s` and a
  maximal torus centralizing it is unique up to conjugation.

Conjugating `T` conjugates `M`, by `TauCeti.HopfIdeal.centralizer_image_conjugate`.

## References

* J. Adams and D. A. Vogan, Jr., *Contragredient representations and characterizing the
  local Langlands correspondence*, arXiv:1201.0496, §6.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Proposition 2.2 and Corollary 11.3.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.10.
-/

public section

open CategoryTheory

namespace TauCeti

open TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace HopfIdeal

variable {I J : HopfIdeal k H}

section Subgroup

variable [IsAlgClosed k]

/-- Two tori with rational points in a subgroup `S` of `G(k)` lie in a closed subgroup of `G` with
points in `S`. -/
private theorem exists_le_le_quotientPointsSubgroup_le {S : Subgroup (WithConv (H →ₐ[k] k))}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hIS : quotientPointsSubgroup H.obj I (CommAlgCat.of k k) ≤ S)
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hJS : quotientPointsSubgroup H.obj J (CommAlgCat.of k k) ≤ S) :
    ∃ D : HopfIdeal k H, D ≤ I ∧ D ≤ J ∧
      quotientPointsSubgroup H.obj D (CommAlgCat.of k k) ≤ S := by
  let F : Bool → HopfIdeal k H := fun b ↦ cond b I J
  have hF (b : Bool) :
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H (F b)) := by
    cases b
    exacts [hJ, hI]
  have hFS (b : Bool) : quotientPointsSubgroup H.obj (F b) (CommAlgCat.of k k) ≤ S := by
    cases b
    exacts [hJS, hIS]
  have (b : Bool) : IsDomain (CommHopfAlgCat.quotient H.obj (F b)) := by
    have : IsReduced (CommHopfAlgCat.quotient H.obj (F b)) := (hF b).geometricallyReduced.isReduced
    have := geometricallyConnectedCommHopfAlgProperty.connectedSpace
      (torusCommHopfAlgProperty.geometricallyConnected k _ (hF b))
    exact CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k _
  let π (b : Bool) := CommHopfAlgCat.mkQuotient H.obj (F b)
  have hle (b : Bool) : commonKernelHopfIdeal π ≤ F b :=
    toIdeal_le_toIdeal.mp <| (commonKernelHopfIdeal_toIdeal_le_ker π b).trans
      (CommHopfAlgCat.mkQuotient_ker H.obj (F b)).le
  refine ⟨commonKernelHopfIdeal π, hle true, hle false, ?_⟩
  rw [quotientPointsSubgroup_commonKernelHopfIdeal_eq_closure, Subgroup.closure_le,
    Set.iUnion_subset_iff]
  rintro b _ ⟨p, rfl⟩
  have hp := quotientPointsHom_mem_quotientPointsSubgroup H.obj (F b) _ p
  rw [quotientPointsHom_apply] at hp
  exact hFS b hp

/-- **Conjugacy of relatively maximal tori.** Over an algebraically closed field, two tori maximal
among those with rational points in a subgroup `S` of `G(k)` are conjugate by an element of `S`. The
subgroup need not be closed. -/
theorem IsMaximalTorusIn.exists_mem_conjugate_eq {S : Subgroup (WithConv (H →ₐ[k] k))}
    (hI : IsMaximalTorusIn H S I) (hJ : IsMaximalTorusIn H S J) :
    ∃ g ∈ S, I.conjugate g = J := by
  obtain ⟨D, hDI, hDJ, hDS⟩ := exists_le_le_quotientPointsSubgroup_le hI.torus hI.points_subset
    hJ.torus hJ.points_subset
  have hI' := (isMaximalTorusIn_quotientPointsSubgroup_iff.mp
    (hI.mono hDS (hI.torus.quotientPointsSubgroup_le_iff.mpr hDI))).right
  have hJ' := (isMaximalTorusIn_quotientPointsSubgroup_iff.mp
    (hJ.mono hDS (hJ.torus.quotientPointsSubgroup_le_iff.mpr hDJ))).right
  obtain ⟨g, hg, h⟩ := exists_mem_quotientPointsSubgroup_conjugate_eq_of_map hDI hDJ
    (hI'.exists_conjugate_eq hJ')
  exact ⟨g, hDS hg, h⟩

/-- Over an algebraically closed field, once `I` cuts out a torus maximal among those with rational
points in a subgroup `S`, the Hopf ideals that do so are exactly the conjugates of `I` by elements
of `S`. -/
theorem IsMaximalTorusIn.isMaximalTorusIn_iff_exists_mem_eq_conjugate
    {S : Subgroup (WithConv (H →ₐ[k] k))} (hI : IsMaximalTorusIn H S I) :
    IsMaximalTorusIn H S J ↔ ∃ g ∈ S, J = I.conjugate g := by
  refine ⟨fun hJ ↦ (hI.exists_mem_conjugate_eq hJ).imp fun _ h ↦ ⟨h.1, h.2.symm⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩
  exact hI.conjugate g fun x ↦ (Subgroup.mem_normalizer_iff.mp (S.le_normalizer hg) x).symm

/-- Over an algebraically closed field, a torus `T` maximal among those with rational points in a
subgroup `S` contains every torus with points in `S` that commutes with `T`. -/
theorem IsMaximalTorusIn.le_of_le_centralizer {S : Subgroup (WithConv (H →ₐ[k] k))}
    (hI : IsMaximalTorusIn H S I)
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hJS : quotientPointsSubgroup H.obj J (CommAlgCat.of k k) ≤ S)
    (hJI : quotientPointsSubgroup H.obj J (CommAlgCat.of k k) ≤
      Subgroup.centralizer (quotientPointsSubgroup H.obj I (CommAlgCat.of k k))) : I ≤ J := by
  -- In the centralizer `E` of `T` in `S`, the torus `T` is central and still maximal.
  let T : Subgroup (WithConv (H →ₐ[k] k)) := quotientPointsSubgroup H.obj I (CommAlgCat.of k k)
  let E := S ⊓ Subgroup.centralizer T
  have hIE : IsMaximalTorusIn H E I := by
    have := hI.torus.isCocomm
    have : IsMulCommutative T :=
      instIsMulCommutativeQuotientPointsSubgroup H.obj I (CommAlgCat.of k k)
    exact hI.mono inf_le_left (le_inf hI.points_subset (Subgroup.le_centralizer T))
  obtain ⟨K, hKJ, hK⟩ := exists_isMaximalTorusIn_le H (S := E) hJ (le_inf hJS hJI)
  obtain ⟨g, hg, hgK⟩ := hIE.exists_mem_conjugate_eq hK
  -- The conjugating point centralizes `T`, so it normalizes `T`.
  have : IsReduced (CommHopfAlgCat.quotient H.obj I) := hI.torus.geometricallyReduced.isReduced
  rwa [← hgK, (I.conjugate_eq_self_iff_mem_normalizer g).mpr
    (Subgroup.centralizer_le_normalizer _ hg.2)] at hKJ

end Subgroup

section Centralizer

variable [IsAlgClosed k] {L : Type*} [Group L] {ι : WithConv (H →ₐ[k] k) →* L} {s : Set L}

/-- **Maximal tori centralizing `s` are conjugate under the centralizer of `s`.** Here `ι` is any
homomorphism from `G(k)` to a group `L`, and `s` is any subset of `L`. -/
theorem IsMaximalTorusIn.exists_mem_centralizer_conjugate_eq
    (hI : IsMaximalTorusIn H (ι ⁻¹' s.centralizer) I)
    (hJ : IsMaximalTorusIn H (ι ⁻¹' s.centralizer) J) :
    ∃ g, ι g ∈ Subgroup.centralizer s ∧ I.conjugate g = J :=
  exists_mem_conjugate_eq (S := (Subgroup.centralizer s).comap ι) hI hJ

/-- **The maximal torus centralizing `s` is determined up to conjugacy by the conjugacy class of
`s`.** Let `T` be a maximal torus centralizing `s`, and `T'` one centralizing the conjugate of `s`
by a point `a` of `G`. Some point of `G` conjugates `T` to `T'` and acts on `s` as `a` does. -/
theorem IsMaximalTorusIn.exists_conj_eq_and_conjugate_eq
    (hI : IsMaximalTorusIn H (ι ⁻¹' s.centralizer) I) (a : WithConv (H →ₐ[k] k))
    (hJ : IsMaximalTorusIn H (ι ⁻¹' (MulAut.conj (ι a) '' s).centralizer) J) :
    ∃ g, (∀ x ∈ s, MulAut.conj (ι g) x = MulAut.conj (ι a) x) ∧ I.conjugate g = J := by
  rw [← conjugate_conjugate_inv J a, isMaximalTorusIn_conjugate_centralizer_iff] at hJ
  obtain ⟨b, hb, h⟩ := hI.exists_mem_centralizer_conjugate_eq hJ
  refine ⟨a * b, fun x hx ↦ ?_, by rw [conjugate_mul, h, conjugate_conjugate_inv]⟩
  have hbx : MulAut.conj (ι b) x = x :=
    mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hb x hx).symm
  rw [map_mul, map_mul, MulAut.mul_apply, hbx]

end Centralizer

end HopfIdeal

end TauCeti
