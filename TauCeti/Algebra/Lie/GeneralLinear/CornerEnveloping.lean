/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Embedding
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

/-!
# Corner embeddings on universal enveloping algebras

An injection `f : m ↪ n` of finite index types embeds `gl m` in `gl n` (`TauCeti.glEmbedding`), and
so induces a homomorphism `U(gl m) → U(gl n)`. This file records how these homomorphisms compose,
and that central elements of the enveloping algebras of nested corners have commuting images: the
image of a smaller corner lies in the image of a larger one, where the central elements of the
larger corner commute with everything. For the chain of upper-left corners `gl 1 ⊆ ⋯ ⊆ gl n` this
is why any choice of central elements of the `U(gl k)`, `k ≤ n`, generates a commutative subalgebra
of `U(gl n)`.

## Main results

* `Function.Embedding.map_glEmbedding_trans_apply`: the homomorphism of a composite injection is
  the composite of the homomorphisms.
* `Function.Embedding.commute_map_glEmbedding_trans_of_mem_center`: the image of a central element
  of a corner commutes with the image of every smaller corner.
* `UniversalEnvelopingAlgebra.map_glEmbedding_castLEEmb_refl` and
  `TauCeti.map_glEmbedding_castSuccEmb_castLEEmb`: the homomorphisms of the chain of upper-left
  corners.
* `TauCeti.commute_map_glEmbedding_castLEEmb_of_mem_center`: the images of central elements of any
  two upper-left corners commute.
-/

public section

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K]

section Embedding

variable {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- The enveloping-algebra map of a composite of corner embeddings is the composite of the
enveloping-algebra maps. -/
theorem _root_.Function.Embedding.map_glEmbedding_trans_apply (f : l ↪ m) (g : m ↪ n)
    (u : UniversalEnvelopingAlgebra K (Matrix l l K)) :
    UniversalEnvelopingAlgebra.map K (glEmbedding K (f.trans g)) u =
      UniversalEnvelopingAlgebra.map K (glEmbedding K g)
        (UniversalEnvelopingAlgebra.map K (glEmbedding K f) u) := by
  rw [glEmbedding_trans, UniversalEnvelopingAlgebra.map_comp, AlgHom.comp_apply]

/-- For nested corner embeddings `l ↪ m ↪ n`, the image of a central element of `U(gl m)` commutes
with the image of `U(gl l)`. -/
theorem _root_.Function.Embedding.commute_map_glEmbedding_trans_of_mem_center (f : l ↪ m)
    (g : m ↪ n) (u : UniversalEnvelopingAlgebra K (Matrix l l K))
    {z : UniversalEnvelopingAlgebra K (Matrix m m K)} (hz : z ∈ Subalgebra.center K _) :
    Commute (UniversalEnvelopingAlgebra.map K (glEmbedding K (f.trans g)) u)
      (UniversalEnvelopingAlgebra.map K (glEmbedding K g) z) := by
  rw [f.map_glEmbedding_trans_apply]
  exact Commute.map (Subalgebra.mem_center_iff.mp hz _) _

end Embedding

section Chain

variable {k n : ℕ}

/-- The enveloping-algebra map of the whole of `gl n`, as an upper-left corner of itself, is the
identity. -/
@[simp]
theorem _root_.UniversalEnvelopingAlgebra.map_glEmbedding_castLEEmb_refl
    (u : UniversalEnvelopingAlgebra K (Matrix (Fin n) (Fin n) K)) :
    UniversalEnvelopingAlgebra.map K (glEmbedding K (Fin.castLEEmb (le_refl n))) u = u := by
  have h : Fin.castLEEmb (le_refl n) = Function.Embedding.refl (Fin n) := by ext; simp
  rw [h, glEmbedding_refl, UniversalEnvelopingAlgebra.map_id, AlgHom.id_apply]

/-- The upper-left corner `gl k` of `gl (n + 1)`, `k ≤ n`, maps through the corner `gl n`. -/
theorem map_glEmbedding_castSuccEmb_castLEEmb (hk : k ≤ n)
    (u : UniversalEnvelopingAlgebra K (Matrix (Fin k) (Fin k) K)) :
    UniversalEnvelopingAlgebra.map K (glEmbedding K Fin.castSuccEmb)
        (UniversalEnvelopingAlgebra.map K (glEmbedding K (Fin.castLEEmb hk)) u) =
      UniversalEnvelopingAlgebra.map K (glEmbedding K (Fin.castLEEmb (hk.trans n.le_succ))) u := by
  have h : Fin.castLEEmb (hk.trans n.le_succ) = (Fin.castLEEmb hk).trans Fin.castSuccEmb := by
    ext; simp
  rw [h, Function.Embedding.map_glEmbedding_trans_apply]

/-- **Central elements of the upper-left corners commute** in `U(gl n)`: for `k, k' ≤ n`, the images
of a central element of `U(gl k)` and of a central element of `U(gl k')` commute. -/
theorem commute_map_glEmbedding_castLEEmb_of_mem_center {k' : ℕ} (hk : k ≤ n) (hk' : k' ≤ n)
    {z : UniversalEnvelopingAlgebra K (Matrix (Fin k) (Fin k) K)}
    {z' : UniversalEnvelopingAlgebra K (Matrix (Fin k') (Fin k') K)}
    (hz : z ∈ Subalgebra.center K _) (hz' : z' ∈ Subalgebra.center K _) :
    Commute (UniversalEnvelopingAlgebra.map K (glEmbedding K (Fin.castLEEmb hk)) z)
      (UniversalEnvelopingAlgebra.map K (glEmbedding K (Fin.castLEEmb hk')) z') := by
  wlog h : k ≤ k' generalizing k k'
  · exact (this hk' hk hz' hz (le_of_not_ge h)).symm
  have hemb : Fin.castLEEmb hk = (Fin.castLEEmb h).trans (Fin.castLEEmb hk') := by
    ext; simp
  rw [hemb]
  exact Function.Embedding.commute_map_glEmbedding_trans_of_mem_center _ _ z hz'

end Chain

end TauCeti
