/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.RelevantPair.Map
public import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.Stabilizer

/-!
# Stabilizer embeddings and intertwining for orthogonal relevant pairs

Given an orthogonal relevant pair `P : OrthogonalRelevantPair Q_W Q_V j` with finite-dimensional
domain `W`, the stabilizer embedding `QuadraticMap.Isometry.stabilizerHom` of `P.embed` gives an
injective group homomorphism `SO(Q_W) →* SO(Q_V)` acting trivially on `W^⊥`. Transporting
relevant pairs along isometric equivalences (defined in
`TauCeti.LinearAlgebra.QuadraticForm.RelevantPair.Map`) intertwines these stabilizer embeddings.

## Main definitions

* `TauCeti.OrthogonalRelevantPair.stabilizerHom`: the stabilizer embedding `SO(Q_W) →* SO(Q_V)`
  acting as the identity on `W^⊥`.
* `TauCeti.FramedOrthogonalRelevantPair.stabilizerHom`: the stabilizer embedding of a framed
  relevant pair.

## Main results

* `TauCeti.OrthogonalRelevantPair.stabilizerHom_injective`,
  `TauCeti.OrthogonalRelevantPair.mem_range_stabilizerHom_iff`: `stabilizerHom` is injective, with
  image the subgroup of `SO(Q_V)` fixing `W^⊥` pointwise.
* `TauCeti.OrthogonalRelevantPair.specialOrthogonalGroupCongr_stabilizerHom`: any intertwining pair
  of isometries intertwines the stabilizer embeddings.
* `TauCeti.OrthogonalRelevantPair.stabilizerHom_map`: transporting a relevant pair intertwines its
  stabilizer embedding.
-/

public section

open Module QuadraticMap QuadraticForm TauCeti.QuadraticMap

namespace TauCeti

/-! ### Stabilizer embedding `SO(Q_W) →* SO(Q_V)` -/

namespace OrthogonalRelevantPair

section Stabilizer

variable {K : Type*} [Field K] [Invertible (2 : K)]
  {W V : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup V] [Module K V]
  {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V} {j : ℕ}
  (P : OrthogonalRelevantPair Q_W Q_V j)

/-- The stabilizer embedding `SO(Q_W) →* SO(Q_V)`, extending an element of `SO(Q_W)` by the
identity on the orthogonal complement `W^⊥`. -/
noncomputable def stabilizerHom :
    specialOrthogonalGroup Q_W →* specialOrthogonalGroup Q_V :=
  letI := P.finiteDimensional_codomain
  P.embed.stabilizerHom P.nondegenerate_domain

/-- Unfolding lemma for `OrthogonalRelevantPair.stabilizerHom` in terms of
`QuadraticMap.Isometry.stabilizerHom`. -/
theorem stabilizerHom_def :
    P.stabilizerHom =
      letI := P.finiteDimensional_codomain
      P.embed.stabilizerHom P.nondegenerate_domain :=
  (rfl)

/-- On the embedded subspace `range P.embed`, `P.stabilizerHom g` acts via `g`. -/
@[simp]
theorem stabilizerHom_apply_embed (g : specialOrthogonalGroup Q_W) (w : W) :
    (P.stabilizerHom g : V ≃ₗ[K] V) (P.embed w) = P.embed ((g : W ≃ₗ[K] W) w) := by
  have := P.finiteDimensional_codomain
  exact P.embed.stabilizerHom_apply_apply P.nondegenerate_domain g w

/-- On the orthogonal complement `W^⊥`, `P.stabilizerHom g` acts as the identity. -/
@[simp]
theorem stabilizerHom_apply_of_mem_orthogonal (g : specialOrthogonalGroup Q_W)
    {v : V} (hv : v ∈ P.orthogonal) :
    (P.stabilizerHom g : V ≃ₗ[K] V) v = v := by
  have := P.finiteDimensional_codomain
  exact P.embed.stabilizerHom_apply_of_mem_orthogonal P.nondegenerate_domain g hv

/-- The stabilizer embedding `SO(Q_W) →* SO(Q_V)` is injective. -/
theorem stabilizerHom_injective : Function.Injective P.stabilizerHom := by
  have := P.finiteDimensional_codomain
  exact P.embed.stabilizerHom_injective P.nondegenerate_domain

/-- **Image of the stabilizer embedding.** An element of `SO(Q_V)` lies in the image of
`P.stabilizerHom` if and only if it fixes `W^⊥` pointwise. -/
theorem mem_range_stabilizerHom_iff {h : specialOrthogonalGroup Q_V} :
    h ∈ P.stabilizerHom.range ↔ ∀ v ∈ P.orthogonal, (h : V ≃ₗ[K] V) v = v := by
  have := P.finiteDimensional_codomain
  exact P.embed.mem_range_stabilizerHom_iff P.nondegenerate_domain P.nondegenerate_codomain

end Stabilizer

end OrthogonalRelevantPair

namespace FramedOrthogonalRelevantPair

variable {K : Type*} [Field K] [Invertible (2 : K)]
  {W V : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup V] [Module K V]
  {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V} {j : ℕ}
  (F : FramedOrthogonalRelevantPair Q_W Q_V j)

/-- The stabilizer embedding `SO(Q_W) →* SO(Q_V)` of a framed relevant pair. -/
noncomputable abbrev stabilizerHom :
    specialOrthogonalGroup Q_W →* specialOrthogonalGroup Q_V :=
  F.toOrthogonalRelevantPair.stabilizerHom

/-- On the embedded subspace `range F.embed`, `F.stabilizerHom g` acts via `g`. -/
@[simp]
theorem stabilizerHom_apply_embed (g : specialOrthogonalGroup Q_W) (w : W) :
    (F.stabilizerHom g : V ≃ₗ[K] V) (F.embed w) = F.embed ((g : W ≃ₗ[K] W) w) :=
  F.toOrthogonalRelevantPair.stabilizerHom_apply_embed g w

/-- The stabilizer embedding fixes the distinguished line vector `F.lineVector`. -/
@[simp]
theorem stabilizerHom_apply_lineVector (g : specialOrthogonalGroup Q_W) :
    (F.stabilizerHom g : V ≃ₗ[K] V) F.lineVector = F.lineVector :=
  F.toOrthogonalRelevantPair.stabilizerHom_apply_of_mem_orthogonal g F.lineVector_mem_orthogonal

/-- The stabilizer embedding fixes every vector in the framed hyperbolic summand. -/
@[simp]
theorem stabilizerHom_apply_hyperbolicMap (g : specialOrthogonalGroup Q_W)
    (x : Fin j → Fin 2 → K) :
    (F.stabilizerHom g : V ≃ₗ[K] V) (F.hyperbolicMap x) = F.hyperbolicMap x :=
  F.toOrthogonalRelevantPair.stabilizerHom_apply_of_mem_orthogonal g
    (F.hyperbolicMap_mem_orthogonal x)

end FramedOrthogonalRelevantPair

/-! ### Intertwining of stabilizer embeddings -/

namespace OrthogonalRelevantPair

section Intertwining

variable {K : Type*} [Field K] [Invertible (2 : K)]
  {W V W' V' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  [AddCommGroup W'] [Module K W'] [AddCommGroup V'] [Module K V']
  {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V}
  {Q_W' : QuadraticForm K W'} {Q_V' : QuadraticForm K V'} {j : ℕ}

/-- **Intertwining of stabilizer embeddings.** Any pair of isometric equivalences `(e_W, e_V)`
intertwining the embeddings of two relevant pairs `P` and `P'` intertwines their stabilizer
embeddings `SO(Q_W) →* SO(Q_V)` and `SO(Q_W') →* SO(Q_V')`. -/
theorem specialOrthogonalGroupCongr_stabilizerHom [FiniteDimensional K W] [FiniteDimensional K W']
    {j' : ℕ} (P : OrthogonalRelevantPair Q_W Q_V j)
    (P' : OrthogonalRelevantPair Q_W' Q_V' j')
    (e_W : Q_W.IsometryEquiv Q_W') (e_V : Q_V.IsometryEquiv Q_V')
    (hcomm : e_V.toIsometry.comp P.embed = P'.embed.comp e_W.toIsometry)
    (g : specialOrthogonalGroup Q_W) :
    e_V.specialOrthogonalGroupCongr (P.stabilizerHom g) =
      P'.stabilizerHom (e_W.specialOrthogonalGroupCongr g) := by
  have := P.finiteDimensional_codomain
  have := P'.finiteDimensional_codomain
  exact P.embed.specialOrthogonalGroupCongr_stabilizerHom P.nondegenerate_domain
    P'.embed P'.nondegenerate_domain e_W e_V hcomm g

/-- Transporting a relevant pair along `(e_W, e_V)` intertwines the stabilizer embeddings. -/
theorem stabilizerHom_map [FiniteDimensional K W] [FiniteDimensional K W']
    (P : OrthogonalRelevantPair Q_W Q_V j)
    (e_W : Q_W.IsometryEquiv Q_W') (e_V : Q_V.IsometryEquiv Q_V')
    (g : specialOrthogonalGroup Q_W) :
    (P.map e_W e_V).stabilizerHom (e_W.specialOrthogonalGroupCongr g) =
      e_V.specialOrthogonalGroupCongr (P.stabilizerHom g) := by
  refine (specialOrthogonalGroupCongr_stabilizerHom P (P.map e_W e_V) e_W e_V ?_ g).symm
  ext w
  simp

end Intertwining

end OrthogonalRelevantPair

end TauCeti
