/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Algebra.Module.GradedModule.EulerCharacteristic

/-!
# Graded complexes in duality

Let `V` and `W` be vector spaces over a field `K`, internally graded by an additive group `ι`
(gradings `G` and `G'`), and let `B : V × W → K` be a bilinear pairing which, for a fixed degree
`c`, pairs the degree-`p` piece `V_p` nondegenerately with the degree-`(c - p)` piece `W_(c - p)`:
a vector of `V_p` pairing to zero with all of `W_(c - p)` vanishes, and conversely. Let `d` and
`d'` be square-zero endomorphisms of `V` and `W`, homogeneous of the same degree `r`, adjoint for
the pairing: `B (d v) w = B v (d' w)`. Then, when the pieces of `W` are finite-dimensional, the
complex `(V, d)` is the graded dual of `(W, d')` up to the shift `p ↦ c - p`, and its homology in
degree `p` has the dimension of the homology of `(W, d')` in degree `c - p`
(`TauCeti.InternalGrading.finrank_homology_piece_eq_of_pairing`):

`dim H_p(V, d) = dim H_(c - p)(W, d')`.

The spaces themselves need not be finite-dimensional, only their pieces. This is the situation of
Heegaard Floer homology, where the complex `CF⁺` of a three-manifold with the reversed orientation
is the graded dual of the complex `CF⁻` of the original one; both are infinite-dimensional over
`𝔽₂`, with finite-dimensional pieces.

The proof compares ranks degree by degree. The pairing of `V_p` with `W_(c - p)` is perfect
(Mathlib's `LinearMap.IsPerfPair.of_injective'`), so it identifies `V_p` with the dual of
`W_(c - p)` (`TauCeti.InternalGrading.finrank_piece_eq_of_pairing`), and, through these
identifications, the block of `d` from `V_p` to `V_(p + r)` becomes the transpose of the block of
`d'` from `W_(c - (p + r))` to `W_(c - p)`, so the two blocks have the same rank
(`TauCeti.InternalGrading.finrank_map_piece_eq_of_pairing`, through Mathlib's
`LinearMap.finrank_range_dualMap_eq_finrank_range`). The homology in each degree is the dimension
of the piece minus the ranks of the two blocks meeting it
(`TauCeti.InternalGrading.finrank_piece_eq_finrank_homology_piece_add`), and `p ↦ c - p`
exchanges the two blocks meeting `V_p` with the two blocks meeting `W_(c - p)`. When the
differentials are linear over larger rings, as for complexes over a polynomial ring, the homology
gradings are compared after restricting scalars to `K`
(`TauCeti.InternalGrading.map_homology_restrictScalars_piece`).

The same identification describes the boundaries themselves: a vector of `V_p` which pairs to zero
with every cycle of `W_(c - p)` is a boundary, since the vectors annihilating the kernel of the
block of `d'` out of `W_(c - p)` form the range of its transpose, the block of `d` into `V_p`
(`TauCeti.InternalGrading.mem_map_piece_of_forall_pairing_eq_zero_left`), and symmetrically
(`TauCeti.InternalGrading.mem_map_piece_of_forall_pairing_eq_zero_right`). So the pairing of
homologies of degrees `p` and `c - p` has no kernel on either side.

## Main results

* `TauCeti.InternalGrading.finrank_piece_eq_of_pairing`: the paired pieces have the same
  dimension.
* `TauCeti.InternalGrading.finrank_map_piece_eq_of_pairing`: adjoint blocks have the same rank.
* `TauCeti.InternalGrading.finrank_homology_piece_eq_of_pairing`: the homology of `d` in degree `p`
  has the dimension of the homology of `d'` in degree `c - p`.
* `TauCeti.InternalGrading.mem_map_piece_of_forall_pairing_eq_zero_left`,
  `TauCeti.InternalGrading.mem_map_piece_of_forall_pairing_eq_zero_right`: a vector pairing to zero
  with all the cycles of the complementary degree is a boundary.
-/

public section

open Module

namespace TauCeti.InternalGrading

variable {K ι V W : Type*} [Field K] [AddCommGroup ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {G : InternalGrading K V ι} {G' : InternalGrading K W ι} {B : V →ₗ[K] W →ₗ[K] K} {c : ι}

section Pieces

variable (hl : ∀ p, ∀ v ∈ G.piece p, (∀ w ∈ G'.piece (c - p), B v w = 0) → v = 0)
  (hr : ∀ p, ∀ w ∈ G'.piece (c - p), (∀ v ∈ G.piece p, B v w = 0) → w = 0)

include hl in
/-- The pairing of `V_p` with `W_(c - p)`, read as a map from `V_p` to the dual of `W_(c - p)`, is
injective. -/
private theorem injective_domRestrict₁₂ (p : ι) :
    Function.Injective (B.domRestrict₁₂ (G.piece p) (G'.piece (c - p))) :=
  (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext <| hl p v v.property fun w hw =>
    congr($hv ⟨w, hw⟩)

include hr in
/-- The pairing of `V_p` with `W_(c - p)`, read as a map from `W_(c - p)` to the dual of `V_p`, is
injective. -/
private theorem injective_flip_domRestrict₁₂ (p : ι) :
    Function.Injective (B.domRestrict₁₂ (G.piece p) (G'.piece (c - p))).flip :=
  (injective_iff_map_eq_zero _).2 fun w hw => Subtype.ext <| hr p w w.property fun v hv =>
    congr($hw ⟨v, hv⟩)

include hl in
/-- When the pieces of `W` are finite-dimensional, so are the pieces of `V`: each embeds into the
dual of a piece of `W`. -/
theorem finiteDimensional_piece_of_pairing (hfin : ∀ q, FiniteDimensional K (G'.piece q))
    (p : ι) : FiniteDimensional K (G.piece p) :=
  have := hfin (c - p)
  Module.Finite.of_injective _ (injective_domRestrict₁₂ hl p)

include hl hr in
/-- When the pieces of `W` are finite-dimensional, the pairing of `V_p` with `W_(c - p)` is
perfect. -/
private theorem isPerfPair_domRestrict₁₂ (hfin : ∀ q, FiniteDimensional K (G'.piece q)) (p : ι) :
    (B.domRestrict₁₂ (G.piece p) (G'.piece (c - p))).IsPerfPair :=
  have := hfin (c - p)
  .of_injective' (injective_domRestrict₁₂ hl p) (injective_flip_domRestrict₁₂ hr p)

include hl hr in
/-- **Paired pieces have the same dimension.** A pairing of `V_p` with the finite-dimensional
`W_(c - p)` which is nondegenerate on both sides identifies each with the dual of the other. -/
theorem finrank_piece_eq_of_pairing (hfin : ∀ q, FiniteDimensional K (G'.piece q)) (p : ι) :
    finrank K (G.piece p) = finrank K (G'.piece (c - p)) :=
  have := finiteDimensional_piece_of_pairing hl hfin p
  have := isPerfPair_domRestrict₁₂ hl hr hfin p
  Module.finrank_of_isPerfPair (B.domRestrict₁₂ (G.piece p) (G'.piece (c - p)))

/-- The image of `P` under `f` has the dimension of the range of `f` restricted to a map from `P`
to a submodule `Q` containing that image. -/
private theorem finrank_map_eq_finrank_range_restrict {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {f : M →ₗ[K] N} {P : Submodule K M} {Q : Submodule K N}
    (h : ∀ v ∈ P, f v ∈ Q) :
    finrank K (P.map f) = finrank K (LinearMap.range (f.restrict h)) := by
  rw [LinearMap.range_restrict,
    (Submodule.comapSubtypeEquivOfLe (Submodule.map_le_iff_le_comap.2 h)).finrank_eq]

variable {d : V →ₗ[K] V} {d' : W →ₗ[K] W} {r : ι}

include hl hr in
/-- **Adjoint blocks have the same rank.** If `d` and `d'` are homogeneous of degree `r` and
adjoint for the pairing, the image under `d` of `V_p` has the dimension of the image under `d'`
of `W_(c - (p + r))`: through the pairing, the block of `d'` from `W_(c - (p + r))` to `W_(c - p)`
is the transpose of the block of `d` from `V_p` to `V_(p + r)`. -/
theorem finrank_map_piece_eq_of_pairing (hfin : ∀ q, FiniteDimensional K (G'.piece q))
    (hhom : LinearMap.IsHomogeneous d G.piece G.piece r)
    (hhom' : LinearMap.IsHomogeneous d' G'.piece G'.piece r) (hB : ∀ v w, B (d v) w = B v (d' w))
    (p : ι) :
    finrank K ((G.piece p).map d) = finrank K ((G'.piece (c - (p + r))).map d') := by
  have := hfin (c - p)
  have := finiteDimensional_piece_of_pairing hl hfin p
  have hmem : ∀ v ∈ G.piece p, d v ∈ G.piece (p + r) := fun _ hv => hhom.map_mem hv
  have hmem' : ∀ w ∈ G'.piece (c - (p + r)), d' w ∈ G'.piece (c - p) := fun _ hw => by
    simpa only [sub_add_eq_sub_sub, sub_add_cancel] using hhom'.map_mem hw
  let A := d.restrict hmem
  let A' := d'.restrict hmem'
  -- Through the pairings, `A` followed by the pairing of `V_(p + r)` is the pairing of `V_p`
  -- followed by the transpose of `A'`.
  have hcomm : B.domRestrict₁₂ (G.piece (p + r)) (G'.piece (c - (p + r))) ∘ₗ A =
      A'.dualMap ∘ₗ B.domRestrict₁₂ (G.piece p) (G'.piece (c - p)) := by
    ext v w
    simp only [LinearMap.comp_apply, LinearMap.domRestrict₁₂_apply, LinearMap.dualMap_apply,
      LinearMap.coe_restrict_apply, A, A', hB]
  -- The pairing of `V_p` is onto the dual of `W_(c - p)`, being perfect.
  have hsurj : LinearMap.range (B.domRestrict₁₂ (G.piece p) (G'.piece (c - p))) = ⊤ :=
    LinearMap.range_eq_top.2 (isPerfPair_domRestrict₁₂ hl hr hfin p).bijective_left.surjective
  -- Precomposed with the surjective pairing of `V_p`, the transpose of `A'` is `A` followed by the
  -- injective pairing of `V_(p + r)`, so its range has the dimension of the range of `A`.
  have hA : finrank K (LinearMap.range A'.dualMap) = finrank K (LinearMap.range A) := by
    rw [← LinearMap.range_comp_of_range_eq_top _ hsurj, ← hcomm, LinearMap.range_comp,
      ← (Submodule.equivMapOfInjective _ (injective_domRestrict₁₂ hl (p + r)) _).finrank_eq]
  -- The transpose of `A'` has the rank of `A'`.
  have hA' : finrank K (LinearMap.range A'.dualMap) = finrank K (LinearMap.range A') :=
    LinearMap.finrank_range_dualMap_eq_finrank_range A'
  rw [finrank_map_eq_finrank_range_restrict hmem, finrank_map_eq_finrank_range_restrict hmem']
  exact hA.symm.trans hA'

include hl hr in
/-- **A vector annihilating the cycles is a boundary.** If `d` and `d'` are homogeneous of degree
`r` and adjoint for the pairing, a vector of `V_p` which pairs to zero with every vector of
`W_(c - p)` killed by `d'` is the image under `d` of a vector of `V_(p - r)`. Through the pairing,
`V_p` is the dual of `W_(c - p)`, the vectors pairing to zero with the kernel of the block of `d'`
out of `W_(c - p)` form the range of its transpose, and that transpose is the block of `d` into
`V_p`. -/
theorem mem_map_piece_of_forall_pairing_eq_zero_left
    (hfin : ∀ q, FiniteDimensional K (G'.piece q))
    (hhom : LinearMap.IsHomogeneous d G.piece G.piece r)
    (hhom' : LinearMap.IsHomogeneous d' G'.piece G'.piece r) (hB : ∀ v w, B (d v) w = B v (d' w))
    {p : ι} {v : V} (hv : v ∈ G.piece p) (h : ∀ w ∈ G'.piece (c - p), d' w = 0 → B v w = 0) :
    v ∈ (G.piece (p - r)).map d := by
  have hmem' : ∀ w ∈ G'.piece (c - p), d' w ∈ G'.piece (c - (p - r)) := fun _ hw => by
    simpa only [sub_sub_eq_add_sub, add_sub_right_comm] using hhom'.map_mem hw
  let A' := d'.restrict hmem'
  -- The functional of `v` on `W_(c - p)` vanishes on the kernel of `A'`, so it is a transpose.
  have hv' : B.domRestrict₁₂ (G.piece p) (G'.piece (c - p)) ⟨v, hv⟩ ∈
      LinearMap.range A'.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun w hw => h w w.property (congrArg Subtype.val hw)
  obtain ⟨φ, hφ⟩ := hv'
  -- The functional `φ` on `W_(c - (p - r))` is the pairing with a vector `u` of `V_(p - r)`.
  obtain ⟨u, rfl⟩ := (isPerfPair_domRestrict₁₂ hl hr hfin (p - r)).bijective_left.surjective φ
  have hdu : d u ∈ G.piece p := by simpa only [sub_add_cancel] using hhom.map_mem u.property
  refine ⟨u, u.property, congrArg Subtype.val (injective_domRestrict₁₂ hl p
    (a₁ := ⟨d u, hdu⟩) (a₂ := ⟨v, hv⟩) ?_)⟩
  rw [← hφ]
  ext w
  simp only [LinearMap.domRestrict₁₂_apply, LinearMap.dualMap_apply, LinearMap.coe_restrict_apply,
    A', hB]

include hl hr in
/-- **A vector annihilating the cycles is a boundary**, on the side of `W`: a vector of `W_(c - p)`
which pairs to zero with every vector of `V_p` killed by `d` is the image under `d'` of a vector
of `W_(c - p - r)`. This is `TauCeti.InternalGrading.mem_map_piece_of_forall_pairing_eq_zero_left`
for the transposed pairing. -/
theorem mem_map_piece_of_forall_pairing_eq_zero_right
    (hfin : ∀ q, FiniteDimensional K (G'.piece q))
    (hhom : LinearMap.IsHomogeneous d G.piece G.piece r)
    (hhom' : LinearMap.IsHomogeneous d' G'.piece G'.piece r) (hB : ∀ v w, B (d v) w = B v (d' w))
    {p : ι} {w : W} (hw : w ∈ G'.piece (c - p)) (h : ∀ v ∈ G.piece p, d v = 0 → B v w = 0) :
    w ∈ (G'.piece (c - p - r)).map d' := by
  have hl' : ∀ p', ∀ w ∈ G'.piece p', (∀ v ∈ G.piece (c - p'), B.flip w v = 0) → w = 0 :=
    fun p' w hw hw0 => hr (c - p') w (by rwa [sub_sub_cancel]) hw0
  have hr' : ∀ p', ∀ v ∈ G.piece (c - p'), (∀ w ∈ G'.piece p', B.flip w v = 0) → v = 0 :=
    fun p' v hv hv0 => hl (c - p') v hv fun w hw => hv0 w (by rwa [sub_sub_cancel] at hw)
  exact mem_map_piece_of_forall_pairing_eq_zero_left (B := B.flip) hl' hr'
    (finiteDimensional_piece_of_pairing hl hfin) hhom' hhom (fun w v => (hB v w).symm) hw
    (by rwa [sub_sub_cancel])

end Pieces

variable {S S' : Type*} [Ring S] [Ring S'] [SMul K S] [SMul K S'] [Module S V] [Module S' W]
  [IsScalarTower K S V] [IsScalarTower K S' W] {d : V →ₗ[S] V} {d' : W →ₗ[S'] W} {r : ι}

/-- **The homology of complexes in duality.** Let `B` pair `V_p` nondegenerately with
`W_(c - p)` for every `p`, the pieces of `W` being finite-dimensional, and let `d` and `d'` be
square-zero endomorphisms of `V` and `W`, homogeneous of the same degree `r` and adjoint for `B`.
Then the homology of `d` in degree `p` has the dimension of the homology of `d'` in degree
`c - p`. The differentials may be linear over larger rings `S` and `S'` acting compatibly with
`K`. -/
theorem finrank_homology_piece_eq_of_pairing
    (hl : ∀ p, ∀ v ∈ G.piece p, (∀ w ∈ G'.piece (c - p), B v w = 0) → v = 0)
    (hr : ∀ p, ∀ w ∈ G'.piece (c - p), (∀ v ∈ G.piece p, B v w = 0) → w = 0)
    (hfin : ∀ q, FiniteDimensional K (G'.piece q))
    (hhom : LinearMap.IsHomogeneous d G.piece G.piece r)
    (hhom' : LinearMap.IsHomogeneous d' G'.piece G'.piece r) (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0)
    (hB : ∀ v w, B (d v) w = B v (d' w)) (p : ι) :
    finrank K ((G.homology hhom hd).piece p) =
      finrank K ((G'.homology hhom' hd').piece (c - p)) := by
  -- Compare the homologies over `K`, where the rank formula applies.
  have hdK : d.restrictScalars K ∘ₗ d.restrictScalars K = 0 := by
    rw [← LinearMap.restrictScalars_comp, hd, LinearMap.restrictScalars_zero]
  have hdK' : d'.restrictScalars K ∘ₗ d'.restrictScalars K = 0 := by
    rw [← LinearMap.restrictScalars_comp, hd', LinearMap.restrictScalars_zero]
  rw [← G.map_homology_restrictScalars_piece hhom hd hdK, LinearEquiv.finrank_map_eq,
    ← G'.map_homology_restrictScalars_piece hhom' hd' hdK', LinearEquiv.finrank_map_eq]
  have hhomK := hhom.restrictScalars K
  have hhomK' := hhom'.restrictScalars K
  have hfinV := finiteDimensional_piece_of_pairing hl hfin
  have hblock := finrank_map_piece_eq_of_pairing hl hr hfin hhomK hhomK' hB
  have h := G.finrank_piece_eq_finrank_homology_piece_add hhomK hdK p
  have h' := G'.finrank_piece_eq_finrank_homology_piece_add hhomK' hdK' (c - p)
  -- The boundaries of each degree are the images of the pieces one step below.
  have hB₁ : G.piece p ⊓ LinearMap.range (d.restrictScalars K) =
      (G.piece (p - r)).map (d.restrictScalars K) := by
    rw [hhomK.map_piece_eq_inf_range, sub_add_cancel]
  have hB₂ : G.piece (p + r) ⊓ LinearMap.range (d.restrictScalars K) =
      (G.piece p).map (d.restrictScalars K) :=
    (hhomK.map_piece_eq_inf_range p).symm
  have hB₁' : G'.piece (c - p) ⊓ LinearMap.range (d'.restrictScalars K) =
      (G'.piece (c - (p + r))).map (d'.restrictScalars K) := by
    rw [hhomK'.map_piece_eq_inf_range, sub_add_eq_sub_sub, sub_add_cancel]
  have hB₂' : G'.piece (c - p + r) ⊓ LinearMap.range (d'.restrictScalars K) =
      (G'.piece (c - p)).map (d'.restrictScalars K) :=
    (hhomK'.map_piece_eq_inf_range (c - p)).symm
  -- The blocks of `d` out of degrees `p - r` and `p` match those of `d'` out of degrees `c - p`
  -- and `c - (p + r)`.
  have hblock₁ : finrank K ((G.piece (p - r)).map (d.restrictScalars K)) =
      finrank K ((G'.piece (c - p)).map (d'.restrictScalars K)) :=
    (hblock (p - r)).trans (by rw [sub_add_cancel])
  rw [hB₁, hB₂, hblock₁, hblock p, finrank_piece_eq_of_pairing hl hr hfin p] at h
  rw [hB₁', hB₂'] at h'
  omega

end TauCeti.InternalGrading
