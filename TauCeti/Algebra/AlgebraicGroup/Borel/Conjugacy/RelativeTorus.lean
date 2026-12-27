/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Relative
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Generation
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Conjugacy of maximal tori in a subgroup of points

Let `G` be an affine group of finite type over an algebraically closed field `k`, and let `S` be a
subgroup of `G(k)`. This file proves that the tori of `G` that are maximal among those with rational
points in `S` (`TauCeti.HopfIdeal.IsMaximalTorusIn`) are conjugate under `S`, and that such a torus
contains every torus with points in `S` that commutes with it. The subgroup `S` need not be closed:
two tori with points in `S` generate a closed connected subgroup of `G` whose points lie in `S`, and
they are maximal tori of that subgroup.

The main case is a centralizer. Let `ι : G(k) → L` be a homomorphism to a group and let `s` be a
subset of `L`, for example the image of a Langlands parameter in an L-group `L` of which `G(k)` is
the normal factor. Let `T` be a torus of `G` maximal among those whose image centralizes `s`, and
let `M` be the centralizer in `L` of the image of `T`, so that `s ⊆ M`. Then `T` is unique up to
conjugation by the points of `G` that centralize `s`, and so is `M`. If a torus centralizes `s` and
`T`, then `T` contains it, so `s` lies in no smaller subgroup of `M` that is the centralizer in `M`
of a torus of `M`. For a real parameter, Adams and Vogan define a packet by means of the subgroup
`M`. The results here show that the choice of `T` does not matter.

Coordinate rings reverse arrows: a larger subgroup has a smaller Hopf ideal, and `I.conjugate g`
cuts out `g T g⁻¹` when `I` cuts out `T`.

## Main results

* `TauCeti.HopfIdeal.isMaximalTorusIn_quotientPointsSubgroup_iff`: the tori maximal among those with
  points in a closed subgroup are the maximal tori of that subgroup.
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
* `TauCeti.HopfIdeal.centralizer_image_conjugate`: conjugating `T` conjugates `M`.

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

/-- The coordinate ring of a torus is reduced. -/
private theorem torusCommHopfAlgProperty.isReduced_quotient {J : HopfIdeal k H}
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J)) :
    IsReduced (CommHopfAlgCat.quotient H.obj J) :=
  isReduced_of_smoothCommHopfAlgProperty (torusCommHopfAlgProperty.smooth k _ hJ)

/-- Over an algebraically closed field, a torus is contained in a closed subgroup as soon as its
rational points are. Hopf ideals reverse inclusion. -/
theorem torusCommHopfAlgProperty.quotientPointsSubgroup_le_iff [IsAlgClosed k]
    {D J : HopfIdeal k H}
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J)) :
    quotientPointsSubgroup H.obj J (CommAlgCat.of k k) ≤
      quotientPointsSubgroup H.obj D (CommAlgCat.of k k) ↔ D ≤ J := by
  have := hJ.isReduced_quotient
  exact ⟨HopfIdeal.le_of_quotientPointsSubgroup_le (K := k),
    fun h ↦ quotientPointsSubgroup_le_of_le H.obj h _⟩

namespace HopfIdeal

variable {D I J : HopfIdeal k H}

/-- A closed subgroup of `D` is a torus exactly when it is one as a closed subgroup of `G`. -/
private theorem torus_quotient_comapOfSurjective_iff
    (J : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient H D)) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H
      (J.comapOfSurjective (Bialgebra.Quotient.mkBialgHom D.toIdeal)
        (CommHopfAlgCat.mkQuotient_surjective H.obj D))) ↔
      torusCommHopfAlgProperty k
        (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.quotient H D) J) :=
  (torusCommHopfAlgProperty k).prop_iff_of_iso (ObjectProperty.isoMk _
    ((FiniteTypeCommHopfAlgCat.mkQuotient H D).hom.quotientIsoOfSurjective
      (CommHopfAlgCat.mkQuotient_surjective H.obj D) J))

section Subgroup

variable [IsAlgClosed k]

/-- **The tori maximal among those with points in a closed subgroup `D` are the maximal tori of
`D`**, over an algebraically closed field. -/
theorem isMaximalTorusIn_quotientPointsSubgroup_iff :
    IsMaximalTorusIn H (quotientPointsSubgroup H.obj D (CommAlgCat.of k k)) I ↔
      D ≤ I ∧ IsMaximalTorus k (FiniteTypeCommHopfAlgCat.quotient H D).obj
        (I.map (Bialgebra.Quotient.mkBialgHom D.toIdeal)) := by
  have hπ : Function.Surjective (Bialgebra.Quotient.mkBialgHom D.toIdeal) :=
    CommHopfAlgCat.mkQuotient_surjective H.obj D
  rw [isMaximalTorusIn_iff, isMaximalTorus_iff]
  constructor
  · rintro ⟨hI, hID, h⟩
    have hDI := hI.quotientPointsSubgroup_le_iff.mp hID
    refine ⟨hDI, (torus_quotient_comapOfSurjective_iff _).mp ?_, fun J hJ hJI ↦ ?_⟩
    · rwa [comapOfSurjective_map_mkBialgHom hDI]
    · -- A torus of `D` containing `I` is a torus of `G` with points in `D`.
      have hJ' := (torus_quotient_comapOfSurjective_iff J).mpr hJ
      have hle : J.comapOfSurjective _ hπ ≤ I := by
        simpa only [comapOfSurjective_map_mkBialgHom hDI] using comapOfSurjective_mono _ hπ hJI
      have hDJ : D ≤ J.comapOfSurjective _ hπ := fun x hx ↦ by
        have hx' : Bialgebra.Quotient.mkBialgHom (R := k) D.toIdeal x = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hx
        rw [mem_comapOfSurjective, hx']
        exact J.toIdeal.zero_mem
      rw [h _ hJ' (hJ'.quotientPointsSubgroup_le_iff.mpr hDJ) hle, map_comapOfSurjective _ _ hπ]
  · rintro ⟨hDI, hI, h⟩
    replace hI := (torus_quotient_comapOfSurjective_iff _).mpr hI
    rw [comapOfSurjective_map_mkBialgHom hDI] at hI
    refine ⟨hI, hI.quotientPointsSubgroup_le_iff.mpr hDI, fun J hJ hJD hJI ↦ le_antisymm ?_ hJI⟩
    have hDJ := hJ.quotientPointsSubgroup_le_iff.mp hJD
    have hle := h (J.map _) ((torus_quotient_comapOfSurjective_iff _).mp
      (by rwa [comapOfSurjective_map_mkBialgHom hDJ])) (map_mono _ hJI)
    simpa only [comapOfSurjective_map_mkBialgHom hDI, comapOfSurjective_map_mkBialgHom hDJ]
      using comapOfSurjective_mono _ hπ hle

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
    have := (hF b).isReduced_quotient
    have := geometricallyConnectedCommHopfAlgProperty.connectedSpace
      (torusCommHopfAlgProperty.geometricallyConnected k _ (hF b))
    exact CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k _
  let π (b : Bool) := CommHopfAlgCat.mkQuotient H.obj (F b)
  have hπ (b : Bool) (x : H) : (π b).hom x = 0 ↔ x ∈ F b :=
    CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj (F b) x
  obtain ⟨D, -, hD, hDS⟩ := HopfAlgebra.exists_hopfIdeal_isPrime_forall_mem_of_toIdeal_le_ker
    (fun b ↦ ((π b).hom : H →ₐ[k] CommHopfAlgCat.quotient H.obj (F b)))
    (fun b _ hx ↦ (π b).hom.counit_eq_zero_of_mem_ker hx) S fun b p ↦ hFS b <|
      (mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun x hx ↦
        (congrArg p ((hπ b x).mpr hx)).trans (map_zero p)
  have hle (b : Bool) : D ≤ F b := fun x hx ↦ (hπ b x).mp (hD b hx)
  exact ⟨D, hle true, hle false, fun z hz ↦
    hDS z ((mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _ _ z).mp hz)⟩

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
  exact hI.conjugate g fun x ↦ by
    rw [SetLike.mem_coe, S.mul_mem_cancel_right (S.inv_mem hg), S.mul_mem_cancel_left hg,
      SetLike.mem_coe]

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
  refine le_trans (hK.torus.quotientPointsSubgroup_le_iff.mp fun x hx ↦ ?_) hKJ
  rw [← hgK] at hx
  obtain ⟨y, rfl⟩ := (MulAut.conj g).surjective x
  have hy := (mul_mul_inv_mem_conjugate_iff I g y).mp hx
  have hc := Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hg).right y hy
  rwa [MulAut.conj_apply, ← hc, mul_inv_cancel_right]

end Subgroup

section Centralizer

variable {L : Type*} [Group L] {ι : WithConv (H →ₐ[k] k) →* L} {s : Set L}

/-- The centralizer in `L` of the image of a conjugate of a closed subgroup of `G` is the conjugate
of the centralizer. -/
theorem centralizer_image_conjugate (ι : WithConv (H →ₐ[k] k) →* L) (I : HopfIdeal k H)
    (g : WithConv (H →ₐ[k] k)) :
    Subgroup.centralizer (ι '' quotientPointsSubgroup H.obj (I.conjugate g) (CommAlgCat.of k k)) =
      (Subgroup.centralizer (ι '' quotientPointsSubgroup H.obj I (CommAlgCat.of k k))).map
        (MulAut.conj (ι g) : L →* L) := by
  rw [MulEquiv.map_centralizer]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := (MulAut.conj g).surjective y
    exact ⟨ι z, ⟨z, (mul_mul_inv_mem_conjugate_iff I g z).mp hy, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨g * z * g⁻¹, (mul_mul_inv_mem_conjugate_iff I g z).mpr hz, by simp⟩

variable [IsAlgClosed k]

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
theorem IsMaximalTorusIn.exists_conj_eq_and_conjugate_eq (a : WithConv (H →ₐ[k] k))
    (hI : IsMaximalTorusIn H (ι ⁻¹' s.centralizer) I)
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
