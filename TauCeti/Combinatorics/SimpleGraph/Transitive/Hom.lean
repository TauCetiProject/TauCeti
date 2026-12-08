/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Core
public import TauCeti.Combinatorics.SimpleGraph.Transitive
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Homomorphisms and vertex-transitive graphs

Averaging over the automorphism group of a finite vertex-transitive graph controls the graph
homomorphisms into it and out of it. The averaging is the counting lemma
`TauCeti.sum_card_filter_smul_mem_mul_natCard`: when a finite group acts transitively on `n`
points, a proportion `#t / n` of the group elements carries a fixed point into a set `t`.

* **The no-homomorphism lemma.** If `G → H` and `H` is vertex-transitive, then
  `|V(G)| / α(G) ≤ |V(H)| / α(H)`. For a coclique `t` of `H` and an automorphism `φ` of `H`, the
  vertices of `G` that `φ ∘ f` sends into `t` form a coclique of `G`, so there are at most `α(G)`
  of them; on average over `φ` there are `|V(G)| #t / |V(H)|`.
* **Cores of vertex-transitive graphs.** If `G` is vertex-transitive and `K` is a core with
  homomorphisms `ι : K → G` and `r : G → K`, then `K` is vertex-transitive and every fibre of `r`
  has `|V(G)| / |V(K)|` vertices; in particular `|V(K)|` divides `|V(G)|`. For every automorphism
  `φ` of `G`, the endomorphism `r ∘ φ ∘ ι` of the core `K` is bijective, so `φ ∘ ι` meets each
  fibre of `r` exactly once.

Taking `G` complete in the no-homomorphism lemma recovers the clique–coclique bound
`SimpleGraph.card_mul_card_le_of_isPretransitive`.

## Main results

* `SimpleGraph.card_mul_card_le_indepNum_mul_card_of_hom`: for a homomorphism `G → H` into a
  vertex-transitive graph and a coclique `t` of `H`, `|V(G)| #t ≤ α(G) |V(H)|`.
* `SimpleGraph.card_mul_indepNum_le_indepNum_mul_card_of_hom` and
  `SimpleGraph.card_div_indepNum_le_of_hom`: the no-homomorphism lemma,
  `|V(G)| α(H) ≤ α(G) |V(H)|`, and its quotient form `|V(G)| / α(G) ≤ |V(H)| / α(H)`.
* `SimpleGraph.IsCore.card_mul_card_fiber_eq`, `SimpleGraph.IsCore.card_dvd_card` and
  `SimpleGraph.IsCore.isVertexTransitive`: for a core `K` homomorphically equivalent to a
  vertex-transitive graph `G`, every homomorphism `G → K` has fibres of the same size
  `|V(G)| / |V(K)|`, so `|V(K)|` divides `|V(G)|`, and `K` is vertex-transitive.
* `SimpleGraph.IsCoreRetract.isVertexTransitive` and `SimpleGraph.IsCoreRetract.card_dvd_card`:
  the same for a core retract.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Theorems 6.13.1 and 6.13.2, p. 123, and Lemma 7.14.2, p. 154.
-/

public section

open Finset

namespace SimpleGraph

variable {U V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

section NoHom

variable [Fintype V] [Fintype W]

/-- **Godsil and Royle, Lemma 7.14.2, per coclique.** For a homomorphism `f : G → H` into a
vertex-transitive graph and a coclique `t` of `H`, `|V(G)| #t ≤ α(G) |V(H)|`. -/
theorem card_mul_card_le_indepNum_mul_card_of_hom (hH : H.IsVertexTransitive) (f : G →g H)
    {t : Finset W} (ht : H.IsIndepSet (t : Set W)) :
    Fintype.card V * #t ≤ G.indepNum * Fintype.card W := by
  classical
  have : Fintype (H ≃g H) := @Fintype.ofFinite _ (Finite.of_injective _ RelIso.toEquiv_injective)
  have := isVertexTransitive_iff_isPretransitive.mp hH
  -- For each automorphism `φ`, the vertices `x` with `φ (f x) ∈ t` form a coclique of `G`.
  have hle (φ : H ≃g H) : #{x : V | φ • f x ∈ t} ≤ G.indepNum :=
    IsIndepSet.card_le_indepNum <| by
      simpa [Set.preimage, RelIso.smul_def] using (φ.toHom.comp f).isIndepSet_preimage ht
  have hsum := TauCeti.sum_card_filter_smul_mem_mul_natCard (G := H ≃g H) f univ t
  rw [card_univ, Nat.card_eq_fintype_card] at hsum
  -- Average over the automorphism group: `|V(G)| #t |Aut H| ≤ α(G) |Aut H| |V(H)|`.
  have hbound : Fintype.card V * #t * Fintype.card (H ≃g H) ≤
      G.indepNum * Fintype.card W * Fintype.card (H ≃g H) := by
    rw [← hsum, mul_right_comm]
    gcongr
    calc ∑ φ : H ≃g H, #{x : V | φ • f x ∈ t} ≤ ∑ _φ : H ≃g H, G.indepNum :=
          sum_le_sum fun φ _ => hle φ
      _ = G.indepNum * Fintype.card (H ≃g H) := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  exact Nat.le_of_mul_le_mul_right hbound Fintype.card_pos

/-- **The no-homomorphism lemma** (Godsil and Royle, Lemma 7.14.2). If `G → H` and `H` is
vertex-transitive, then `|V(G)| α(H) ≤ α(G) |V(H)|`. -/
theorem card_mul_indepNum_le_indepNum_mul_card_of_hom (hH : H.IsVertexTransitive)
    (f : G →g H) : Fintype.card V * H.indepNum ≤ G.indepNum * Fintype.card W := by
  obtain ⟨t, ht⟩ := H.exists_isNIndepSet_indepNum
  rw [← ht.card_eq]
  exact card_mul_card_le_indepNum_mul_card_of_hom hH f ht.isIndepSet

/-- **The no-homomorphism lemma** (Godsil and Royle, Lemma 7.14.2). If `G → H` and `H` is
vertex-transitive, then `|V(G)| / α(G) ≤ |V(H)| / α(H)`. On the empty vertex type of `G` the
left side is `0 / 0 = 0`. -/
theorem card_div_indepNum_le_of_hom (hH : H.IsVertexTransitive) (f : G →g H) :
    (Fintype.card V : ℝ) / G.indepNum ≤ Fintype.card W / H.indepNum := by
  have h := card_mul_indepNum_le_indepNum_mul_card_of_hom hH f
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x⟩⟩
  · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  -- A nonempty graph has a coclique of size `1`, here `{x}` and `{f x}`.
  have hG : 0 < G.indepNum :=
    IsIndepSet.card_le_indepNum (t := {x}) (by simp [IsIndepSet])
  have hH' : 0 < H.indepNum :=
    IsIndepSet.card_le_indepNum (t := {f x}) (by simp [IsIndepSet])
  rw [div_le_div_iff₀ (by exact_mod_cast hG) (by exact_mod_cast hH')]
  exact_mod_cast h.trans_eq (mul_comm _ _)

end NoHom

section Core

/-- **Godsil and Royle, Theorem 6.13.2.** Let `G` be vertex-transitive and let `K` be a core
with homomorphisms `ι : K → G` and `r : G → K`. Then every fibre of `r` has `|V(G)| / |V(K)|`
vertices. -/
theorem IsCore.card_mul_card_fiber_eq [Fintype U] [Fintype V] [DecidableEq U] (hK : K.IsCore)
    (hG : G.IsVertexTransitive) (ι : K →g G) (r : G →g K) (z : U) :
    Fintype.card U * #{x : V | r x = z} = Fintype.card V := by
  classical
  have : Fintype (G ≃g G) := @Fintype.ofFinite _ (Finite.of_injective _ RelIso.toEquiv_injective)
  have := isVertexTransitive_iff_isPretransitive.mp hG
  -- For each automorphism `φ`, exactly one vertex `u` of `K` has `r (φ (ι u)) = z`.
  have hone (φ : G ≃g G) : #{u : U | φ • ι u ∈ ({x : V | r x = z} : Finset V)} = 1 := by
    obtain ⟨u, hu, huniq⟩ := (hK.bijective ((r.comp φ.toHom).comp ι)).existsUnique z
    rw [card_eq_one]
    refine ⟨u, eq_singleton_iff_unique_mem.mpr ⟨?_, fun v hv => huniq v ?_⟩⟩ <;>
      simp_all [RelIso.smul_def]
  have hsum := TauCeti.sum_card_filter_smul_mem_mul_natCard (G := G ≃g G) ι univ
    ({x : V | r x = z} : Finset V)
  simp only [hone, sum_const, card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card] at hsum
  -- Averaging gives `|Aut G| |V(G)| = |V(K)| #(r⁻¹ z) |Aut G|`.
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos (hsum.symm.trans (mul_comm _ _))

/-- **Godsil and Royle, Theorem 6.13.2.** If `G` is vertex-transitive and `K` is a core with
homomorphisms `K → G` and `G → K`, then `|V(K)|` divides `|V(G)|`. -/
theorem IsCore.card_dvd_card [Fintype U] [Fintype V] (hK : K.IsCore) (hG : G.IsVertexTransitive)
    (ι : K →g G) (r : G →g K) : Fintype.card U ∣ Fintype.card V := by
  classical
  rcases isEmpty_or_nonempty U with hU | ⟨⟨z⟩⟩
  · -- With no vertex in `K`, the homomorphism `r` forces `G` to be empty too.
    have : IsEmpty V := r.toFun.isEmpty
    simp
  · exact ⟨_, (hK.card_mul_card_fiber_eq hG ι r z).symm⟩

/-- **Godsil and Royle, Theorem 6.13.1.** If `G` is vertex-transitive and `K` is a core with
homomorphisms `K → G` and `G → K`, then `K` is vertex-transitive. -/
theorem IsCore.isVertexTransitive [Finite U] (hK : K.IsCore) (hG : G.IsVertexTransitive)
    (ι : K →g G) (r : G →g K) : K.IsVertexTransitive := by
  rw [isVertexTransitive_iff] at hG ⊢
  intro u v
  obtain ⟨φ, hφ⟩ := hG (ι u) (ι v)
  -- The automorphisms `ρ = r ∘ ι` and `ψ = r ∘ φ ∘ ι` of `K` send `v` and `u` to `r (ι v)`.
  let ρ := (r.comp ι).isoOfBijective (hK.bijective _)
  let ψ := ((r.comp φ.toHom).comp ι).isoOfBijective (hK.bijective _)
  refine ⟨ψ.trans ρ.symm, ?_⟩
  rw [RelIso.trans_apply, RelIso.symm_apply_eq]
  simp [ρ, ψ, hφ]

end Core

section CoreRetract

/-- **Godsil and Royle, Theorem 6.13.1.** A core retract of a vertex-transitive graph is
vertex-transitive. -/
theorem IsCoreRetract.isVertexTransitive {s : Finset V} (hs : G.IsCoreRetract s)
    (hG : G.IsVertexTransitive) : (G.induce (s : Set V)).IsVertexTransitive :=
  let ⟨r⟩ := hs.nonempty_hom
  hs.isCore.isVertexTransitive hG (Embedding.induce (s : Set V)).toHom r

/-- **Godsil and Royle, Theorem 6.13.2.** The order of a core retract of a vertex-transitive graph
divides the order of the graph. -/
theorem IsCoreRetract.card_dvd_card [Fintype V] {s : Finset V} (hs : G.IsCoreRetract s)
    (hG : G.IsVertexTransitive) : #s ∣ Fintype.card V := by
  classical
  obtain ⟨r⟩ := hs.nonempty_hom
  simpa using hs.isCore.card_dvd_card hG (Embedding.induce (s : Set V)).toHom r

end CoreRetract

end SimpleGraph
