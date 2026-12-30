/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5, Claude Opus 4.8
-/
module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Dimensions of submodules

Dimension-counting criteria for nontrivial submodule intersection: two subspaces of a
finite-dimensional space whose dimensions sum to more than the ambient dimension meet
nontrivially, as do three subspaces whose dimensions sum to more than twice the ambient dimension,
and a subspace of rank greater than the rank of a linear map `f` meets `ker f`
nontrivially. Two distinct hyperplanes of a finite-dimensional space meet in a subspace of
codimension two (`Submodule.finrank_inf_add_two_eq_of_ne`). Dually, the preimage of a subspace
`W` under a linear map out of an `m`-dimensional space has codimension at most the codimension
of `W`; without finiteness, the codimension (the rank of the quotient) of a preimage is at most
that of the submodule. The kernel of a linear map has codimension at most the rank of its
codomain (`LinearMap.lift_rank_quotient_ker_le`); over a division ring, every subspace whose
codimension is at most the rank of a target is the kernel of a map into that target
(`Submodule.exists_linearMap_ker_eq_of_lift_rank_quotient_le`). The codimension of an
intersection is at most the sum of the codimensions. Hence an `(n + d)`-dimensional subspace
meets a subspace of codimension at most `d` in a subspace containing an `n`-dimensional one
(`Submodule.exists_le_inf_finrank_eq`). A
subspace whose codimension is less than the number of factors of a finite product maps onto one
of the factors under every surjection onto the product
(`Submodule.exists_map_proj_comp_eq_top_of_rank_quotient_lt`). A set spans a subspace of
dimension at least `n` exactly when it contains `n` linearly independent vectors, and a subspace
of rank at least `k` contains a subspace of rank exactly `k`; for `1 ≤ k ≤ rank E`, every
vector lies in a subspace of rank exactly `k`. Two disjoint subspaces of a
finite-dimensional subspace `U` have dimensions adding to at most that of `U`, with equality
when every element of `U` is a sum of elements of the two
(`Submodule.finrank_inf_add_finrank_inf_eq`).
A submodule of `finrank` at least two contains two linearly independent vectors
(`Submodule.exists_linearIndependent_pair_of_two_le_finrank`).
A subspace of dimension at least three contains `x` outside `𝕜 ∙ a` and `z` outside
`span 𝕜 {a, x}`. A proper subspace of a proper finite-dimensional subspace `P` can be enlarged to a
distinct subspace of the same dimension as `P`.
A finite-dimensional subspace spanning the whole space together with `V`, of dimension at most the
codimension of `V`, is a complement of `V`; here `V` itself may be infinite-dimensional. Dually, a
subspace disjoint from `H`, of dimension at least the finite codimension of `H`, is a complement
of `H` (`Submodule.isCompl_of_disjoint_of_finrank_le`). In finite dimension `n`, a subspace has
codimension `k ≤ n` exactly when it has dimension `n - k`
(`Submodule.rank_quotient_eq_natCast_iff`).

The rank of a product `V.prod W` of free submodules is the sum of their ranks over any
semiring satisfying the strong rank condition. Consequently, the rank of a product map
`f.prodMap g` with free ranges is the sum of the ranks of `f` and `g`. The dimension of the range
of a linear map is unchanged by composing on the left with an injective map and on the right with a
surjective one, and composing on the left with a map that does not lower the dimension of the range
does not enlarge the kernel. Conjugating an endomorphism by a linear equivalence preserves the
dimension of its kernel, and a linear equivalence preserves a finite rank across universes
(`LinearEquiv.rank_eq_natCast_iff`).
The kernel of a surjection from a finite-dimensional space has dimension the difference of the
dimensions, an endomorphism of a finite module over a ring with the rank–nullity property has
kernel and cokernel of the same `finrank`, and the preimage of a submodule `p` inside another
submodule `q` has the same `finrank` as the intersection `p ⊓ q`
(`Submodule.finrank_comap_subtype`). The preimage of a
finite-dimensional subspace `p` under a map `f` with finite-dimensional kernel has dimension
`dim (range f ⊓ p) + dim (ker f)` (`LinearMap.finrank_comap`). An `R`-submodule of
rank less than `ℵ₀` has finite-dimensional `K`-span over any division ring `K` receiving `R`
faithfully (`Submodule.finiteDimensional_span_of_rank_lt_aleph0`). Two finite-dimensional subspaces
of equal dimension are exchanged by a linear automorphism of the ambient space
(`Submodule.exists_linearEquiv_mem_iff`), which need not itself be finite-dimensional. The
dimensions of the subspaces of a finite-dimensional space `E` are exactly `0, …, dim E`
(`Submodule.range_finrank`, with `Finset` form `Submodule.image_finrank_eq_range`).

The span `⨆ i ∈ t, M i` of finitely many finite-dimensional subspaces is finite-dimensional
(`Submodule.finiteDimensional_biSup`, an instance) of dimension at most `∑ i ∈ t, dim M i`
(`Submodule.finrank_biSup_le_sum`); in particular the images of a subspace `C` under maps `B s`,
`s ∈ t`, span at most `#t dim C` dimensions (`Submodule.finrank_biSup_map_le`), so restricting
the maps to a subspace `U` lowers the dimension of the span of their images by at most
`#t (dim E - dim U)` (`TauCeti.finrank_biSup_range_le`). Adding the image
of `A : V → W` to a subspace `F` adds `dim V - dim A⁻¹(F)` dimensions
(`LinearMap.finrank_sup_range_add_finrank_comap`). A linearly independent family of `k` vectors in
`range f ⊓ X` makes the preimage of `X` under `f` at least `k`-dimensional
(`LinearMap.card_le_finrank_comap_of_linearIndependent`).

An increasing family `V` and a decreasing family `W` of `k` subspaces with
`dim (V l ⊓ W j) ≥ l - j + 1` for `j ≤ l` admit a `k`-dimensional subspace `U` meeting each `V j`
in dimension at least `j + 1` and each `W j` in dimension at least `k - j`
(`TauCeti.exists_submodule_le_finrank_inf`); this is the dimension count behind Wielandt's
lemma on flags of complementary dimensions. Its step adds one vector `u ∉ U` to a
finite-dimensional `U`, which raises the dimension by one in any ambient space
(`TauCeti.finrank_sup_span_singleton_eq_add_one`); as a cardinal, the dimension of any subspace
`U` goes up by one (`TauCeti.rank_sup_span_singleton_eq_add_one`).

A finite family in a torsion-free module over a domain with the strong rank condition that contains
a nonzero vector spans a submodule of positive `finrank`
(`TauCeti.finrank_span_range_pos_of_ne_zero`).

`TauCeti.finrank_biSup_range_le` is adapted from grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic PBC), file `src/New/Spanning/SecondMoment/FewTranslates.lean`,
`New.finrank_biSup_range_le`.
-/

public section

open Module (finrank)

universe u v

namespace Submodule

variable {𝕜 : Type*}

section DivisionRing

variable [DivisionRing 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]

/-- Adjoining one vector to a subspace raises its dimension by at most one, without a finiteness
assumption on the ambient space. For an infinite-dimensional `K` the left side is the junk
value `0`. -/
theorem finrank_sup_span_singleton_le (K : Submodule 𝕜 E) (v : E) :
    finrank 𝕜 ↥(K ⊔ 𝕜 ∙ v) ≤ finrank 𝕜 K + 1 := by
  by_cases hK : FiniteDimensional 𝕜 K
  · refine (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
    simpa using finrank_span_le_card ({v} : Set E)
  · have : ¬FiniteDimensional 𝕜 ↥(K ⊔ 𝕜 ∙ v) := fun h ↦
      hK (Submodule.finiteDimensional_of_le (le_sup_left : K ≤ K ⊔ 𝕜 ∙ v))
    rw [Module.finrank_of_not_finite this]
    exact Nat.zero_le _

/-- Intersecting with a fixed subspace gives a supermodular dimension function. -/
theorem finrank_inf_add_finrank_inf_le (U V H : Submodule 𝕜 E) [FiniteDimensional 𝕜 H] :
    finrank 𝕜 ↥(U ⊓ H) + finrank 𝕜 ↥(V ⊓ H) ≤
      finrank 𝕜 ↥((U ⊓ V) ⊓ H) + finrank 𝕜 ↥((U ⊔ V) ⊓ H) := by
  have hdim := finrank_sup_add_finrank_inf_eq (U ⊓ H) (V ⊓ H)
  have hsub : (U ⊓ H) ⊔ (V ⊓ H) ≤ (U ⊔ V) ⊓ H :=
    sup_le (inf_le_inf_right H le_sup_left) (inf_le_inf_right H le_sup_right)
  have hle := finrank_mono hsub
  have hinf : (U ⊓ H) ⊓ (V ⊓ H) = (U ⊓ V) ⊓ H := by
    simp only [inf_assoc, inf_left_comm, inf_idem]
  rw [hinf] at hdim
  omega

/-- Two subspaces whose dimensions sum to more than the dimension of the ambient
space have nontrivial intersection. -/
theorem inf_ne_bot_of_finrank_lt [FiniteDimensional 𝕜 E] {V W : Submodule 𝕜 E}
    (h : finrank 𝕜 E < finrank 𝕜 V + finrank 𝕜 W) : V ⊓ W ≠ ⊥ := fun hbot =>
  absurd (Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.mpr hbot))
    (by omega)

/-- Two distinct hyperplanes of a finite-dimensional space meet in a subspace of codimension
two. -/
theorem finrank_inf_add_two_eq_of_ne [FiniteDimensional 𝕜 E] {P Q : Submodule 𝕜 E}
    (hP : finrank 𝕜 P + 1 = finrank 𝕜 E) (hQ : finrank 𝕜 Q + 1 = finrank 𝕜 E) (hPQ : P ≠ Q) :
    finrank 𝕜 ↥(P ⊓ Q) + 2 = finrank 𝕜 E := by
  have hlt : P < P ⊔ Q := lt_of_le_of_ne le_sup_left fun h ↦
    hPQ (eq_of_le_of_finrank_eq (h ▸ le_sup_right) (by omega)).symm
  have h₁ := finrank_lt_finrank_of_lt hlt
  have h₂ := (P ⊔ Q).finrank_le
  have h₃ := finrank_sup_add_finrank_inf_eq P Q
  omega

/-
Call sites supply `E` explicitly. Leaving it to unification makes the elaborator look for an
`AddCommGroup` structure on a space -- of linear maps, of tensors -- whose `AddCommMonoid`
structure is already fixed, which it does not find quickly.
-/

/-- Two disjoint subspaces of a finite-dimensional subspace `U` have dimensions adding to at most
that of `U`. This is the relative form of `Submodule.finrank_add_finrank_le_of_disjoint`, which
bounds them by the dimension of the ambient space. -/
theorem finrank_add_finrank_le_of_disjoint_of_le {S T U : Submodule 𝕜 E} [FiniteDimensional 𝕜 U]
    (h : Disjoint S T) (hS : S ≤ U) (hT : T ≤ U) :
    finrank 𝕜 S + finrank 𝕜 T ≤ finrank 𝕜 U := by
  have := finiteDimensional_of_le hS
  have := finiteDimensional_of_le hT
  rw [← finrank_sup_add_finrank_inf_eq, h.eq_bot, finrank_bot, add_zero]
  exact finrank_mono (sup_le hS hT)

/-- The equality case of `Submodule.finrank_add_finrank_le_of_disjoint_of_le`: if `A` and `B` are
disjoint and every element of a finite-dimensional subspace `P` is the sum of an element of
`P ⊓ A` and one of `P ⊓ B`, the dimensions of these two pieces add up to that of `P`. -/
theorem finrank_inf_add_finrank_inf_eq {P A B : Submodule 𝕜 E} [FiniteDimensional 𝕜 P]
    (hAB : Disjoint A B) (h : ∀ x ∈ P, ∃ a ∈ P ⊓ A, ∃ b ∈ P ⊓ B, a + b = x) :
    finrank 𝕜 ↥(P ⊓ A) + finrank 𝕜 ↥(P ⊓ B) = finrank 𝕜 P := by
  have := finiteDimensional_of_le (inf_le_left : P ⊓ A ≤ P)
  have := finiteDimensional_of_le (inf_le_left : P ⊓ B ≤ P)
  have hsup : P ⊓ A ⊔ P ⊓ B = P := le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := h x hx
    exact add_mem_sup ha hb
  have hinf : P ⊓ A ⊓ (P ⊓ B) = ⊥ :=
    eq_bot_iff.2 fun x hx ↦ hAB.le_bot ⟨hx.1.2, hx.2.2⟩
  rw [← finrank_sup_add_finrank_inf_eq, hsup, hinf, finrank_bot, add_zero]

/-- Three subspaces whose dimensions sum to more than twice the dimension of the ambient
space have nontrivial common intersection. -/
theorem inf_inf_ne_bot_of_finrank_lt [FiniteDimensional 𝕜 E] {U V W : Submodule 𝕜 E}
    (h : 2 * finrank 𝕜 E < finrank 𝕜 U + finrank 𝕜 V + finrank 𝕜 W) : U ⊓ V ⊓ W ≠ ⊥ := by
  have hUV := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hle := (U ⊔ V).finrank_le
  exact inf_ne_bot_of_finrank_lt (by omega)

/-- The preimage of a subspace `W` under a linear map `f : M → N` of finite-dimensional spaces
has codimension at most the codimension of `W`: `dim M + dim W ≤ dim (f⁻¹ W) + dim N`. -/
theorem finrank_add_finrank_le_finrank_comap_add_finrank {M N : Type*} [AddCommGroup M]
    [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N] [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (f : M →ₗ[𝕜] N) (W : Submodule 𝕜 N) :
    finrank 𝕜 M + finrank 𝕜 W ≤ finrank 𝕜 (W.comap f) + finrank 𝕜 N := by
  -- The preimage is the kernel of `M → N ⧸ W`; apply rank–nullity to that map.
  have hker : LinearMap.ker (W.mkQ ∘ₗ f) = W.comap f := by
    rw [LinearMap.ker_comp, ker_mkQ]
  have h₁ := LinearMap.finrank_range_add_finrank_ker (W.mkQ ∘ₗ f)
  have h₂ := (W.mkQ ∘ₗ f).range.finrank_le
  have h₃ := W.finrank_quotient_add_finrank
  rw [hker] at h₁
  omega

/-- The codimension of an intersection is at most the sum of the codimensions:
`E ⧸ (p ⊓ q)` embeds into `(E ⧸ p) × (E ⧸ q)`. No finiteness is assumed. -/
theorem rank_quotient_inf_le (p q : Submodule 𝕜 E) :
    Module.rank 𝕜 (E ⧸ (p ⊓ q)) ≤ Module.rank 𝕜 (E ⧸ p) + Module.rank 𝕜 (E ⧸ q) := by
  have hker : LinearMap.ker (p.mkQ.prod q.mkQ) = p ⊓ q := by
    rw [LinearMap.ker_prod, ker_mkQ, ker_mkQ]
  rw [← rank_prod', ← hker, (p.mkQ.prod q.mkQ).quotKerEquivRange.rank_eq]
  exact Submodule.rank_le _

/-- A set spans a subspace of dimension at least `n` exactly when it contains `n` linearly
independent vectors. -/
theorem le_finrank_span_iff_exists_linearIndependent {s : Set E} [Module.Finite 𝕜 (span 𝕜 s)]
    {n : ℕ} :
    n ≤ finrank 𝕜 (span 𝕜 s) ↔ ∃ v : Fin n → E, LinearIndependent 𝕜 v ∧ ∀ i, v i ∈ s := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, hvs⟩ ↦ ?_⟩
  · obtain ⟨f, hfs, -, hf⟩ := exists_fun_fin_finrank_span_eq 𝕜 s
    exact ⟨f ∘ Fin.castLE h, hf.comp _ (Fin.castLE_injective h), fun i ↦ hfs _⟩
  · have := finrank_mono (span_mono (R := 𝕜) (Set.range_subset_iff.2 hvs))
    rwa [finrank_span_eq_card hv, Fintype.card_fin] at this

/-- A finite-dimensional subspace `S` which spans the whole space together with `V`, and whose
dimension is at most the codimension of `V`, is a complement of `V`. Indeed `S` maps onto
`E ⧸ V`, so the two dimensions agree and the map is injective. -/
theorem isCompl_of_codisjoint_of_finrank_le {V S : Submodule 𝕜 E} [FiniteDimensional 𝕜 S]
    (h : Codisjoint V S) (hrank : finrank 𝕜 S ≤ finrank 𝕜 (E ⧸ V)) : IsCompl V S := by
  let φ : S →ₗ[𝕜] E ⧸ V := V.mkQ ∘ₗ S.subtype
  have hφ : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, range_subtype, map_mkQ_eq_top]
    exact h.eq_top
  have : FiniteDimensional 𝕜 (E ⧸ V) := Module.Finite.of_surjective φ hφ
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hrank.antisymm (LinearMap.finrank_le_finrank_of_surjective hφ))).mpr hφ
  refine ⟨disjoint_def.mpr fun x hxV hxS ↦ ?_, h⟩
  have : φ ⟨x, hxS⟩ = φ 0 := by simpa [φ] using hxV
  simpa using congrArg Subtype.val (hinj this)

/-- A subspace `W` disjoint from `H`, whose dimension is at least the finite codimension of `H`,
is a complement of `H`. Indeed `W` embeds in `E ⧸ H`, so the two dimensions agree and the
embedding is onto. -/
theorem isCompl_of_disjoint_of_finrank_le {W H : Submodule 𝕜 E} [FiniteDimensional 𝕜 (E ⧸ H)]
    (h : Disjoint W H) (hrank : finrank 𝕜 (E ⧸ H) ≤ finrank 𝕜 W) : IsCompl W H := by
  let φ : W →ₗ[𝕜] E ⧸ H := H.mkQ.domRestrict W
  have hφ : Function.Injective φ := LinearMap.injective_domRestrict_iff.2 (by rwa [ker_mkQ])
  have : FiniteDimensional 𝕜 W := Module.Finite.of_injective φ hφ
  have hsurj : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 <|
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((LinearMap.finrank_le_finrank_of_injective hφ).antisymm hrank)).1 hφ
  rw [LinearMap.range_domRestrict, map_mkQ_eq_top, sup_comm] at hsurj
  exact ⟨h, codisjoint_iff.2 hsurj⟩

/-- In finite dimension `n`, a subspace has codimension `k ≤ n` exactly when it has dimension
`n - k`. -/
theorem rank_quotient_eq_natCast_iff [FiniteDimensional 𝕜 E] (H : Submodule 𝕜 E) {k : ℕ}
    (hk : k ≤ finrank 𝕜 E) :
    Module.rank 𝕜 (E ⧸ H) = k ↔ Module.rank 𝕜 H = (finrank 𝕜 E - k : ℕ) := by
  have := H.finrank_quotient_add_finrank
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, Nat.cast_inj, Nat.cast_inj]
  omega

/-- A subspace of rank at least `k` contains a subspace of rank exactly `k`: the span of `k`
linearly independent vectors of it. The rank of `M` may be an infinite cardinal. -/
theorem exists_le_rank_eq {M : Submodule 𝕜 E} {k : ℕ} (hk : (k : Cardinal) ≤ Module.rank 𝕜 M) :
    ∃ N ≤ M, Module.rank 𝕜 N = k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hk
  have hv' : LinearIndependent 𝕜 (M.subtype ∘ v) := hv.map' M.subtype M.ker_subtype
  have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range (M.subtype ∘ v))
  refine ⟨span 𝕜 (Set.range (M.subtype ∘ v)),
    span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (v i).property), ?_⟩
  rw [← Module.finrank_eq_rank, finrank_span_eq_card hv', Fintype.card_fin]

/-- Every vector `v` of `E` lies in a subspace of rank exactly `k`, for each `1 ≤ k ≤ rank E`;
the rank of `E` may be an infinite cardinal. -/
theorem exists_mem_rank_eq (v : E) {k : ℕ} (hk : k ≠ 0)
    (hkE : (k : Cardinal) ≤ Module.rank 𝕜 E) :
    ∃ N : Submodule 𝕜 E, v ∈ N ∧ Module.rank 𝕜 N = k := by
  rcases eq_or_ne v 0 with rfl | hv
  · obtain ⟨N, -, hN⟩ := exists_le_rank_eq (M := ⊤) (by rwa [rank_top 𝕜 E])
    exact ⟨N, N.zero_mem, hN⟩
  -- Extend `{v}` to an independent set `t` of cardinality `rank E`, then take the span of a
  -- `k`-element subset of `t` containing `v`.
  obtain ⟨t, hvt, ht, hti⟩ :=
    exists_linearIndepOn_of_lt_rank ((linearIndepOn_singleton_iff 𝕜 (v := id)).2 hv)
  obtain ⟨r, hvr, hrt, hr⟩ := Set.exists_superset_subset_encard_eq hvt
    (s := {v}) (k := k) (by simpa using Nat.one_le_iff_ne_zero.2 hk) <| by
      rw [← Set.toENat_cardinalMk, ht]
      simpa using Cardinal.toENat.monotone' hkE
  refine ⟨span 𝕜 r, subset_span (hvr rfl), ?_⟩
  rw [rank_span_set (hti.mono hrt), ← Cardinal.toENat_eq_natCast, Set.toENat_cardinalMk, hr]

/-- The linear-algebra core of the transverse level disc, kernel part. If `T` has dimension
`dim G + 1`, `T` and the kernel of a surjection `π` span the space, and some `v ∈ T` with
`dg v ≠ 0` for a linear form `dg` lies in the kernel of `π`, then `T ⊓ ker dg` meets `ker π`
trivially, that is, `π` is injective on `T ⊓ ker dg`. -/
theorem disjoint_inf_ker_ker_of_finrank_eq_succ {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    {T : Submodule 𝕜 E} {π : E →ₗ[𝕜] G} {dg : E →ₗ[𝕜] 𝕜} {v : E}
    (hπs : Function.Surjective π) (hTπ : T ⊔ LinearMap.ker π = ⊤)
    (hdim : Module.finrank 𝕜 T = Module.finrank 𝕜 G + 1) (hvs : v ∈ T) (hvπ : π v = 0)
    (hgv : dg v ≠ 0) :
    Disjoint (T ⊓ LinearMap.ker dg) (LinearMap.ker π) := by
  have : FiniteDimensional 𝕜 T := Module.finite_of_finrank_eq_succ hdim
  have hv0 : v ≠ 0 := by rintro rfl; exact hgv (map_zero _)
  have hsurj : Function.Surjective (π.domRestrict T) :=
    (LinearMap.surjective_domRestrict_iff hπs).2 (codisjoint_iff.2 hTπ)
  have : FiniteDimensional 𝕜 G := Module.Finite.of_surjective _ hsurj
  have hker : LinearMap.ker (π.domRestrict T) = (T ⊓ LinearMap.ker π).comap T.subtype := by
    rw [LinearMap.ker_domRestrict, Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  have hkerπ := LinearMap.finrank_range_add_finrank_ker (π.domRestrict T)
  rw [LinearMap.range_eq_top_of_surjective _ hsurj, finrank_top, hker,
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at hkerπ
  have hline : T ⊓ LinearMap.ker π = 𝕜 ∙ v :=
    eq_span_singleton_of_mem_of_finrank_eq_one (by omega) ⟨hvs, hvπ⟩ hv0
  rw [disjoint_iff, inf_right_comm, hline]
  exact (Submodule.disjoint_span_singleton_of_notMem
    (s := LinearMap.ker dg) fun h ↦ hgv (LinearMap.mem_ker.1 h)).symm.eq_bot

/-- A subspace with more dimensions than a finite set has elements contains a vector outside the
span of the set. -/
theorem exists_mem_notMem_span_of_ncard_lt {V : Submodule 𝕜 E} {s : Set E} (hs : s.Finite)
    (h : s.ncard < finrank 𝕜 V) : ∃ z ∈ V, z ∉ span 𝕜 s := by
  by_contra! hz
  have : Module.Finite 𝕜 V := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional 𝕜 (span 𝕜 s) := FiniteDimensional.span_of_finite 𝕜 hs
  have h1 := Submodule.finrank_mono (fun u hu ↦ hz u hu : V ≤ span 𝕜 s)
  have h2 := finrank_span_le_ncard (R := 𝕜) s hs
  omega

/-- A subspace of dimension at least three contains a vector `x` outside `𝕜 ∙ a` and a vector `z`
outside `span {a, x}`. -/
theorem exists_mem_notMem_span_pair {V : Submodule 𝕜 E} (a : E) (h : 3 ≤ finrank 𝕜 V) :
    ∃ x ∈ V, x ∉ 𝕜 ∙ a ∧ ∃ z ∈ V, z ∉ span 𝕜 {a, x} := by
  obtain ⟨x, hxV, hxa⟩ := exists_mem_notMem_span_of_ncard_lt (V := V) (Set.finite_singleton a)
    (by rw [Set.ncard_singleton]; omega)
  refine ⟨x, hxV, hxa, exists_mem_notMem_span_of_ncard_lt (Set.toFinite _) ?_⟩
  have := Set.ncard_insert_le a ({x} : Set E)
  rw [Set.ncard_singleton] at this
  omega

/-- A proper subspace `K₀ < P` of a proper finite-dimensional subspace `P < ⊤` can be enlarged
to a subspace `Q ≠ P` of the same dimension as `P`. -/
theorem exists_finrank_eq_and_le_and_ne {P K₀ : Submodule 𝕜 E} [FiniteDimensional 𝕜 P]
    (hK₀ : K₀ < P) (hP : P ≠ ⊤) :
    ∃ Q : Submodule 𝕜 E, finrank 𝕜 Q = finrank 𝕜 P ∧ K₀ ≤ Q ∧ Q ≠ P := by
  obtain ⟨v, hvP⟩ : ∃ v : E, v ∉ P := by by_contra! h; exact hP (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨W, hW⟩ := exists_isCompl K₀
  have hmod : K₀ ⊔ (P ⊓ W) = P := by
    rw [inf_comm P W, ← sup_inf_assoc_of_le W hK₀.le, hW.sup_eq_top, top_inf_eq]
  have hdisj : Disjoint K₀ (P ⊓ W) := hW.disjoint.mono_right inf_le_right
  have : FiniteDimensional 𝕜 K₀ := finiteDimensional_of_le hK₀.le
  have : FiniteDimensional 𝕜 ↥(P ⊓ W) := finiteDimensional_of_le inf_le_left
  have hsum := finrank_sup_add_finrank_inf_eq K₀ (P ⊓ W)
  rw [hmod, hdisj.eq_bot, finrank_bot, add_zero] at hsum
  obtain ⟨M, hMPW, hMr⟩ := exists_le_rank_eq (M := P ⊓ W) (k := finrank 𝕜 ↥(P ⊓ W) - 1)
    (by rw [← Module.finrank_eq_rank]; exact_mod_cast Nat.sub_le _ _)
  have : FiniteDimensional 𝕜 M := finiteDimensional_of_le hMPW
  have hMd : finrank 𝕜 M = finrank 𝕜 ↥(P ⊓ W) - 1 := by
    rw [← Module.finrank_eq_rank] at hMr; exact_mod_cast hMr
  have h1 := (hdisj.mono_right hMPW).eq_bot ▸ finrank_sup_add_finrank_inf_eq K₀ M
  have h2 := (disjoint_span_singleton_of_notMem fun hv =>
    hvP (sup_le hK₀.le (hMPW.trans inf_le_left) hv)).eq_bot ▸
      finrank_sup_add_finrank_inf_eq (K₀ ⊔ M) (𝕜 ∙ v)
  simp only [finrank_bot, add_zero, finrank_span_singleton fun (h : v = 0) => hvP (h ▸ P.zero_mem)]
    at h1 h2
  have := finrank_lt_finrank_of_lt hK₀
  exact ⟨(K₀ ⊔ M) ⊔ (𝕜 ∙ v), by omega, le_sup_left.trans le_sup_left,
    fun hQP => hvP (hQP ▸ mem_sup_right (mem_span_singleton_self v))⟩

/-- **Subspaces of equal finite dimension are exchanged by a linear automorphism.** In any
vector space `E` over a division ring `𝕜`, two finite-dimensional subspaces of the same dimension
are mapped onto each other by a linear automorphism of `E` (`E` itself need not be
finite-dimensional). -/
theorem exists_linearEquiv_mem_iff (V L : Submodule 𝕜 E) [FiniteDimensional 𝕜 V]
    [FiniteDimensional 𝕜 L] (h : finrank 𝕜 V = finrank 𝕜 L) :
    ∃ g : E ≃ₗ[𝕜] E, ∀ z, z ∈ V ↔ g z ∈ L := by
  let f := LinearEquiv.ofFinrankEq V L h
  obtain ⟨g, hg⟩ := V.exists_linearEquiv_restrict_eq f
  refine ⟨g, fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · simp [← hg ⟨z, hz⟩]
  · set w := f.symm ⟨g z, hz⟩
    have hw : g w = g z := by rw [← hg w, LinearEquiv.apply_symm_apply]
    exact g.injective hw ▸ w.property

variable [FiniteDimensional 𝕜 E] in
/-- The dimensions of the subspaces of `E` are `0, 1, …, dim E`. -/
theorem range_finrank :
    Set.range (fun U : Submodule 𝕜 E ↦ finrank 𝕜 U) = Set.Iic (finrank 𝕜 E) := by
  refine Set.Subset.antisymm ?_ fun p hp ↦ ?_
  · rintro _ ⟨U, rfl⟩
    exact Submodule.finrank_le U
  · obtain ⟨f, hf⟩ : ∃ f : (Fin p → 𝕜) →ₗ[𝕜] E, Function.Injective f :=
      finrank_le_iff_exists_linearMap.1 (by simpa using hp)
    exact ⟨_, (LinearMap.finrank_range_of_inj hf).trans (Module.finrank_fin_fun 𝕜)⟩

variable [FiniteDimensional 𝕜 E] in
/-- `range_finrank` for finitely many subspaces: the image of `Finset.univ` under the dimension is
`{0, 1, …, dim E}`. -/
theorem image_finrank_eq_range [Fintype (Submodule 𝕜 E)] :
    Finset.univ.image (fun U : Submodule 𝕜 E ↦ finrank 𝕜 U) = Finset.range (finrank 𝕜 E + 1) := by
  ext p
  simpa [Nat.lt_succ_iff] using Set.ext_iff.1 (range_finrank (𝕜 := 𝕜) (E := E)) p

/-- The span of finitely many finite-dimensional subspaces is finite-dimensional. -/
instance finiteDimensional_biSup {ι : Type*} (M : ι → Submodule 𝕜 E)
    [∀ i, FiniteDimensional 𝕜 (M i)] (t : Finset ι) : FiniteDimensional 𝕜 ↥(⨆ i ∈ t, M i) := by
  rw [← Finset.sup_eq_iSup]
  infer_instance

/-- The span of finitely many finite-dimensional subspaces has dimension at most the sum of their
dimensions. -/
theorem finrank_biSup_le_sum {ι : Type*} (M : ι → Submodule 𝕜 E) [∀ i, FiniteDimensional 𝕜 (M i)]
    (t : Finset ι) : finrank 𝕜 ↥(⨆ i ∈ t, M i) ≤ ∑ i ∈ t, finrank 𝕜 (M i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [← Finset.sup_eq_iSup, Finset.sup_empty, finrank_bot, Finset.sum_empty]
  | insert s t hs ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hs]
    exact (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

open Finset in
/-- The images of a subspace `C` under the maps `B s`, `s ∈ t`, span at most `#t dim C`
dimensions. -/
theorem finrank_biSup_map_le {Θ G : Type*} [AddCommGroup G] [Module 𝕜 G] (B : Θ → E →ₗ[𝕜] G)
    (t : Finset Θ) (C : Submodule 𝕜 E) [FiniteDimensional 𝕜 C] :
    finrank 𝕜 ↥(⨆ s ∈ t, C.map (B s)) ≤ #t * finrank 𝕜 C :=
  (finrank_biSup_le_sum _ t).trans <| by
    simpa using Finset.sum_le_sum fun s (_ : s ∈ t) ↦ finrank_map_le (B s) C

open Finset in
/-- **Restricting a few maps to a subspace.** Restricting the maps `B s`, `s ∈ t`, to a subspace
`U` lowers the dimension of the span of their images by at most `#t (dim E - dim U)`. -/
theorem _root_.TauCeti.finrank_biSup_range_le [FiniteDimensional 𝕜 E] {Θ G : Type*}
    [AddCommGroup G] [Module 𝕜 G] (B : Θ → E →ₗ[𝕜] G) (t : Finset Θ) (U : Submodule 𝕜 E) :
    finrank 𝕜 ↥(⨆ s ∈ t, LinearMap.range (B s)) ≤
      finrank 𝕜 ↥(⨆ s ∈ t, U.map (B s)) + #t * (finrank 𝕜 E - finrank 𝕜 U) := by
  obtain ⟨C, hC⟩ : ∃ C : Submodule 𝕜 E, IsCompl U C := U.exists_isCompl
  have h_dim : finrank 𝕜 E - finrank 𝕜 U = finrank 𝕜 C := by
    rw [← finrank_add_eq_of_isCompl hC, Nat.add_sub_cancel_left]
  have h_split : ⨆ s ∈ t, LinearMap.range (B s) =
      (⨆ s ∈ t, U.map (B s)) ⊔ ⨆ s ∈ t, C.map (B s) := by
    simp only [← iSup_sup_eq, ← map_sup, hC.sup_eq_top, map_top]
  rw [h_dim, h_split]
  exact (finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left (finrank_biSup_map_le B t C) _)

/-- **A subspace of small codimension maps onto one factor.** Let `f` be a surjective linear map
from `E` onto a finite product `Π i, F i`. If a subspace `W` of `E` has codimension (the rank of
`E ⧸ W`) less than the number of factors, then `W` maps onto at least one factor `F i`. Over `ℤ`
this fails: `W = 2ℤ × 2ℤ` in `ℤ × ℤ` has codimension zero but maps onto neither factor. -/
theorem exists_map_proj_comp_eq_top_of_rank_quotient_lt (W : Submodule 𝕜 E) {ι : Type*}
    [Fintype ι] {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)]
    {f : E →ₗ[𝕜] Π i, F i} (hf : Function.Surjective f)
    (hW : Module.rank 𝕜 (E ⧸ W) < Fintype.card ι) :
    ∃ i, W.map (LinearMap.proj i ∘ₗ f) = ⊤ := by
  by_contra! h
  choose φ hφ hWφ using fun i ↦ (W.map (LinearMap.proj i ∘ₗ f)).exists_le_ker_of_lt_top
    (h i).lt_top
  -- The functionals `φ i`, one on each factor, give a map `E → (ι → 𝕜)` vanishing on `W`.
  let Φ : E →ₗ[𝕜] ι → 𝕜 := LinearMap.pi (fun i ↦ φ i ∘ₗ LinearMap.proj i) ∘ₗ f
  have hWΦ : W ≤ LinearMap.ker Φ := fun w hw ↦ funext fun i ↦
    hWφ i (mem_map_of_mem (f := LinearMap.proj i ∘ₗ f) hw)
  -- It is onto, since each `φ i` is a nonzero functional and `f` is onto.
  have hΦ : Function.Surjective Φ := by
    intro t
    have hv (i : ι) : ∃ v, φ i v ≠ 0 := by
      by_contra! hi
      exact hφ i (LinearMap.ext hi)
    choose v hv using hv
    obtain ⟨x, hx⟩ := hf fun i ↦ (t i * (φ i (v i))⁻¹) • v i
    refine ⟨x, funext fun i ↦ ?_⟩
    simp [Φ, hx, inv_mul_cancel_right₀ (hv i)]
  have hle := LinearMap.lift_rank_le_of_surjective (W.liftQ Φ hWΦ)
    (by rwa [← LinearMap.range_eq_top, range_liftQ, LinearMap.range_eq_top])
  rw [rank_fun', Cardinal.lift_natCast, Cardinal.natCast_le_lift_iff] at hle
  exact hle.not_gt hW

end DivisionRing

/-- A submodule meeting the kernel of `f` trivially has rank at most the rank of `f`, since `f`
maps it injectively into its range. -/
theorem lift_rank_le_of_disjoint_ker [Ring 𝕜] {M : Type u} {N : Type v}
    [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
    {V : Submodule 𝕜 M} {f : M →ₗ[𝕜] N} (h : Disjoint V (LinearMap.ker f)) :
    Cardinal.lift.{v} (Module.rank 𝕜 V) ≤ Cardinal.lift.{u} f.rank := by
  apply (f.rangeRestrict.domRestrict V).lift_rank_le_of_injective
  simpa only [LinearMap.injective_domRestrict_iff, LinearMap.ker_rangeRestrict] using h

/-- The kernel of a linear map has codimension at most the rank of the codomain: the quotient by
the kernel is isomorphic to the range. No finiteness is assumed. -/
theorem _root_.LinearMap.lift_rank_quotient_ker_le {R : Type*} {M : Type u} {N : Type v} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    Cardinal.lift.{v} (Module.rank R (M ⧸ LinearMap.ker f)) ≤
      Cardinal.lift.{u} (Module.rank R N) := by
  rw [f.quotKerEquivRange.lift_rank_eq]
  exact Cardinal.lift_le.mpr (Submodule.rank_le _)

/-- Over a division ring, a subspace `p` of `M` whose codimension is at most the rank of `N` is
the kernel of a linear map `M →ₗ[K] N`: the quotient `M ⧸ p` embeds into `N`. No finiteness is
assumed. -/
theorem exists_linearMap_ker_eq_of_lift_rank_quotient_le {K : Type*} {M : Type u}
    {N : Type v} [DivisionRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (p : Submodule K M)
    (h : Cardinal.lift.{v} (Module.rank K (M ⧸ p)) ≤ Cardinal.lift.{u} (Module.rank K N)) :
    ∃ f : M →ₗ[K] N, LinearMap.ker f = p := by
  obtain ⟨g, hg⟩ := lift_rank_le_iff_exists_linearMap.mp h
  exact ⟨g ∘ₗ p.mkQ,
    by rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hg), p.ker_mkQ]⟩

/-- The preimage of a submodule has codimension at most that of the submodule:
`M ⧸ p.comap f` embeds into `N ⧸ p`. No finiteness is assumed. -/
theorem lift_rank_quotient_comap_le [Ring 𝕜] {M : Type u} {N : Type v}
    [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
    (p : Submodule 𝕜 N) (f : M →ₗ[𝕜] N) :
    Cardinal.lift.{v} (Module.rank 𝕜 (M ⧸ p.comap f)) ≤
      Cardinal.lift.{u} (Module.rank 𝕜 (N ⧸ p)) := by
  apply LinearMap.lift_rank_le_of_injective ((p.comap f).mapQ p f le_rfl)
  rw [← LinearMap.ker_eq_bot, ker_mapQ, mkQ_map_self]

/-- The preimage of a submodule of codimension at most `n` has codimension at most `n`. -/
theorem rank_quotient_comap_le_of_le [Ring 𝕜] {M : Type u} {N : Type v}
    [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
    {p : Submodule 𝕜 N} {n : ℕ} (hp : Module.rank 𝕜 (N ⧸ p) ≤ n) (f : M →ₗ[𝕜] N) :
    Module.rank 𝕜 (M ⧸ p.comap f) ≤ n :=
  Cardinal.lift_le_natCast_iff.mp ((p.lift_rank_quotient_comap_le f).trans
    (Cardinal.lift_le_natCast_iff.mpr hp))

/-- A submodule of rank greater than `n` contains a nonzero vector of the kernel of every linear
map `f` of rank at most `n`. -/
theorem exists_mem_ker_ne_zero_of_rank_lt [Ring 𝕜] {M : Type u} {N : Type v}
    [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
    {V : Submodule 𝕜 M} {f : M →ₗ[𝕜] N} {n : ℕ} (hV : n < Module.rank 𝕜 V) (hf : f.rank ≤ n) :
    ∃ x ∈ V, x ∈ LinearMap.ker f ∧ x ≠ 0 := by
  by_contra! h
  have hle := (lift_rank_le_of_disjoint_ker (disjoint_def.mpr h)).trans (Cardinal.lift_le.mpr hf)
  rw [Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] at hle
  exact hle.not_gt hV

/-- A submodule of `finrank` at least two contains two linearly independent vectors. -/
theorem exists_linearIndependent_pair_of_two_le_finrank [Semiring 𝕜] {M : Type*}
    [AddCommMonoid M] [Module 𝕜 M] {W : Submodule 𝕜 M} (h : 2 ≤ finrank 𝕜 W) :
    ∃ e ∈ W, ∃ e' ∈ W, LinearIndependent 𝕜 ![e, e'] := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
  refine ⟨f 0, (f 0).property, f 1, (f 1).property, ?_⟩
  convert hf.map_injOn W.subtype W.injective_subtype.injOn using 1
  ext i
  fin_cases i <;> rfl

/-- The rank of a product of free submodules is the sum of their ranks. -/
theorem rank_prod [Semiring 𝕜] [StrongRankCondition 𝕜] {M : Type u} {N : Type v}
    [AddCommMonoid M] [Module 𝕜 M] [AddCommMonoid N] [Module 𝕜 N]
    (V : Submodule 𝕜 M) (W : Submodule 𝕜 N) [Module.Free 𝕜 V] [Module.Free 𝕜 W] :
    Module.rank 𝕜 (V.prod W) =
      Cardinal.lift.{v} (Module.rank 𝕜 V) + Cardinal.lift.{u} (Module.rank 𝕜 W) := by
  rw [(V.prodEquiv W).rank_eq, _root_.rank_prod]

/-- If an `R`-submodule `M` of a `K`-vector space has `R`-rank less than `ℵ₀`, then its `K`-span
is finite-dimensional over `K`. -/
theorem finiteDimensional_span_of_rank_lt_aleph0
    {R V : Type*} [CommRing R] [Nontrivial R] [AddCommGroup V] [Module R V]
    (M : Submodule R V) (K : Type*) [DivisionRing K] [SMulWithZero R K] [FaithfulSMul R K]
    [IsScalarTower R K K] [Module K V] [IsScalarTower R K V]
    (hM : Module.rank R M < Cardinal.aleph0) :
    FiniteDimensional K (span K (M : Set V)) :=
  Module.rank_lt_aleph0_iff.mp ((Submodule.rank_span_le_rank M).trans_lt hM)

/-- The dimension of a submodule `p` pulled back to `q` via `q.subtype` equals the dimension of the
intersection `p ⊓ q`. -/
theorem finrank_comap_subtype {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (p q : Submodule R M) :
    finrank R ↥(p.comap q.subtype) = finrank R ↥(p ⊓ q) := by
  rw [← q.finrank_map_subtype_eq, map_comap_eq, range_subtype, inf_comm]

/-- A submodule `M` of dimension `n + d` meets a submodule `L` of codimension at most `d` in a
subspace containing an `n`-dimensional submodule. -/
theorem exists_le_inf_finrank_eq [DivisionRing 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    {L M : Submodule 𝕜 E} {n d : ℕ} (hL : Module.rank 𝕜 (E ⧸ L) ≤ d)
    (hM : finrank 𝕜 M = n + d) : ∃ N ≤ M ⊓ L, finrank 𝕜 N = n := by
  rcases Nat.eq_zero_or_pos (n + d) with h | h
  · exact ⟨⊥, bot_le, by rw [finrank_bot]; omega⟩
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  -- The preimage of `L` in `M` has codimension at most `d` there, and it is `M ⊓ L`.
  have hq : finrank 𝕜 (M ⧸ L.comap M.subtype) ≤ d :=
    Module.finrank_le_of_rank_le (rank_quotient_comap_le_of_le hL M.subtype)
  have hsum := (L.comap M.subtype).finrank_quotient_add_finrank
  rw [finrank_comap_subtype, inf_comm] at hsum
  have : FiniteDimensional 𝕜 ↥(M ⊓ L) := finiteDimensional_inf_left M L
  obtain ⟨N, hN, hNr⟩ := exists_le_rank_eq (M := M ⊓ L) (k := n) (by
    rw [← Module.finrank_eq_rank, Nat.cast_le]
    omega)
  exact ⟨N, hN, Module.finrank_eq_of_rank_eq hNr⟩

end Submodule

namespace LinearMap

variable {𝕜 M N : Type*} {M' : Type u} {N' : Type v} [Semiring 𝕜] [StrongRankCondition 𝕜]
  [AddCommMonoid M] [Module 𝕜 M] [AddCommMonoid N] [Module 𝕜 N]
  [AddCommMonoid M'] [Module 𝕜 M'] [AddCommMonoid N'] [Module 𝕜 N']

/-- The rank of a product map with free ranges is the sum of the ranks of its components. -/
theorem rank_prodMap (f : M →ₗ[𝕜] M') (g : N →ₗ[𝕜] N')
    [Module.Free 𝕜 f.range] [Module.Free 𝕜 g.range] :
    (f.prodMap g).rank = Cardinal.lift.{v} f.rank + Cardinal.lift.{u} g.rank := by
  rw [LinearMap.rank, range_prodMap, Submodule.rank_prod]

omit [StrongRankCondition 𝕜] in
/-- The dimension of the range of a linear map is unchanged by composing on the left with an
injective map and on the right with a surjective one. -/
theorem finrank_range_comp_comp {V : Type*} [AddCommMonoid V] [Module 𝕜 V] (A : N →ₗ[𝕜] N')
    (L : M →ₗ[𝕜] N) (B : V →ₗ[𝕜] M) (hA : Function.Injective A) (hB : Function.Surjective B) :
    finrank 𝕜 (range (A ∘ₗ L ∘ₗ B)) = finrank 𝕜 (range L) := by
  rw [range_comp, range_comp_of_range_eq_top _ (range_eq_top.2 hB)]
  exact (Submodule.equivMapOfInjective _ hA _).finrank_eq.symm

/-- If composing a map `A` of finite rank on the left with `P` does not lower the dimension of its
range, then it does not enlarge its kernel: `ker (P ∘ A) = ker A`. Indeed `P` is then injective on
the range of `A`. -/
theorem ker_comp_eq_of_finrank_range_le {K V V₂ V₃ : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    (A : V →ₗ[K] V₂) (P : V₂ →ₗ[K] V₃) [FiniteDimensional K (range A)]
    (h : finrank K (range A) ≤ finrank K (range (P ∘ₗ A))) : ker (P ∘ₗ A) = ker A := by
  refine le_antisymm (fun v hv ↦ ?_) (ker_le_ker_comp A P)
  -- The restriction of `P` to the range of `A` has the same range as `P ∘ A`, hence trivial kernel.
  set P' := P ∘ₗ (range A).subtype
  have hrange : range P' = range (P ∘ₗ A) := by
    rw [range_comp, range_comp, Submodule.range_subtype]
  have hP' := P'.finrank_range_add_finrank_ker
  rw [hrange] at hP'
  have hker : ker P' = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have hAv : (⟨A v, mem_range_self A v⟩ : range A) ∈ ker P' := by
    simpa [P'] using mem_ker.1 hv
  rw [hker, Submodule.mem_bot] at hAv
  exact congrArg Subtype.val hAv

end LinearMap

namespace LinearMap

/-- **Rank–nullity for a surjection**: the kernel of a surjective linear map from a
finite module has dimension the difference of the dimensions. -/
theorem finrank_ker_eq_sub_of_surjective {K : Type*} {M : Type v} {N : Type*} [Ring K]
    [HasRankNullity.{v} K] [StrongRankCondition K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (hf : Function.Surjective f) :
    Module.finrank K (ker f) = Module.finrank K M - Module.finrank K N := by
  have h := (ker f).finrank_quotient_add_finrank
  rw [(f.quotKerEquivOfSurjective hf).finrank_eq] at h
  omega

/-- An endomorphism of a finite module over a ring with the rank–nullity property, such as a
division ring or a commutative domain, has kernel and cokernel of the same `finrank`. -/
theorem finrank_quotient_range_eq_finrank_ker {K : Type*} {V : Type v} [Ring K]
    [HasRankNullity.{v} K] [StrongRankCondition K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (T : V →ₗ[K] V) :
    Module.finrank K (V ⧸ range T) = Module.finrank K (ker T) := by
  have h₁ := Submodule.finrank_quotient_add_finrank (range T)
  have h₂ := T.finrank_range_add_finrank_ker
  omega

/-- The `finrank` form of `LinearMap.rank_comap`: the preimage of a finite-dimensional subspace
`p` under a linear map with finite-dimensional kernel has dimension
`dim (range f ⊓ p) + dim (ker f)`. -/
theorem finrank_comap {K : Type*} {M : Type u} {N : Type v} [DivisionRing K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (p : Submodule K N)
    [FiniteDimensional K p] [FiniteDimensional K (ker f)] :
    Module.finrank K (p.comap f) = Module.finrank K (range f ⊓ p :) + Module.finrank K (ker f) := by
  have h := f.lift_rank_comap p
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  simp only [Cardinal.lift_natCast, ← Nat.cast_add] at h
  exact_mod_cast h

/-- The preimage of a finite-dimensional subspace `p` under a surjective linear map with
finite-dimensional kernel has dimension `dim p + dim (ker f)`. -/
theorem finrank_comap_of_surjective {K : Type*} {M : Type u} {N : Type v} [DivisionRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {f : M →ₗ[K] N}
    (hf : Function.Surjective f) (p : Submodule K N) [FiniteDimensional K p]
    [FiniteDimensional K (ker f)] :
    Module.finrank K (p.comap f) = Module.finrank K p + Module.finrank K (ker f) := by
  rw [finrank_comap, range_eq_top.mpr hf, top_inf_eq]

/-- **Adding the image of a map.** Adding `range A` to `F` adds `dim V - dim A⁻¹(F)` dimensions:
`dim (F + A V) + dim A⁻¹(F) = dim F + dim V`. -/
theorem finrank_sup_range_add_finrank_comap {K V W : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (A : V →ₗ[K] W)
    (F : Submodule K W) [FiniteDimensional K F] :
    finrank K ↥(F ⊔ range A) + finrank K (F.comap A) = finrank K F + finrank K V := by
  have h_comap := A.finrank_comap F
  rw [inf_comm] at h_comap
  have h_sup := Submodule.finrank_sup_add_finrank_inf_eq F (range A)
  have h_rank := A.finrank_range_add_finrank_ker
  omega

/-- If a linearly independent family `x : ι → W` lies in the range of `f : V → W` and in a
subspace `X`, then the preimage of `X` under `f` has dimension at least the number of members
of the family. -/
theorem card_le_finrank_comap_of_linearIndependent {K V W ι : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    [Fintype ι] (f : V →ₗ[K] W) {x : ι → W} (hx : LinearIndependent K x) {X : Submodule K W}
    (hxX : ∀ i, x i ∈ range f ⊓ X) : Fintype.card ι ≤ finrank K (X.comap f) := by
  have hle : Submodule.span K (Set.range x) ≤ (X.comap f).map f := by
    rw [Submodule.map_comap_eq]
    exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hxX i)
  rw [← finrank_span_eq_card hx]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le f _)

end LinearMap

namespace LinearEquiv

/-- Conjugate endomorphisms have kernels of the same dimension. -/
@[simp]
theorem finrank_ker_conj {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) (f : Module.End R M) :
    finrank R (LinearMap.ker (e.conj f)) = finrank R (LinearMap.ker f) := by
  rw [ker_conj, finrank_map_eq]

/-- Linearly equivalent modules have the same finite rank, across universes. -/
theorem rank_eq_natCast_iff {R : Type*} {M : Type u} {N : Type v} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) {k : ℕ} :
    Module.rank R M = k ↔ Module.rank R N = k := by
  rw [← Cardinal.lift_eq_natCast_iff.{u, v}, e.lift_rank_eq, Cardinal.lift_eq_natCast_iff]

end LinearEquiv

namespace TauCeti

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/-- If every finite linearly independent subset of `s` has at most `n` elements, then the span of
`s` is finite-dimensional, of dimension at most `n`. -/
theorem finite_span_and_finrank_span_le {s : Set E} {n : ℕ}
    (h : ∀ t : Finset E, (t : Set E) ⊆ s → LinearIndependent K ((↑) : t → E) → t.card ≤ n) :
    Module.Finite K (Submodule.span K s) ∧ finrank K (Submodule.span K s) ≤ n := by
  obtain ⟨b, hbs, hb, hli⟩ := exists_linearIndependent K s
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, htb, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have := h t (htb.trans hbs) (hli.comp _ (Set.inclusion_injective htb))
    omega
  lift b to Finset E using hfin
  rw [← hb]
  exact ⟨.span_of_finite K b.finite_toSet, (finrank_span_finset_eq_card hli).trans_le (h b hbs hli)⟩

/-- Adding a vector `u ∉ U` to a finite-dimensional subspace `U` raises its dimension by one.
Unlike `Submodule.finrank_sup_span_singleton`, the ambient space need not be finite-dimensional. -/
theorem finrank_sup_span_singleton_eq_add_one {U : Submodule K E} [FiniteDimensional K U] {u : E}
    (hu : u ∉ U) : finrank K (U ⊔ K ∙ u : Submodule K E) = finrank K U + 1 := by
  have hu0 : u ≠ 0 := fun h0 ↦ hu (h0 ▸ U.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ u)
  rw [((Submodule.disjoint_span_singleton' hu0).2 hu).eq_bot, finrank_bot,
    finrank_span_singleton hu0] at h
  omega

/-- Adding a vector `u ∉ U` to a subspace `U` raises its dimension, as a cardinal, by one. Neither
`U` nor the ambient space need be finite-dimensional. -/
theorem rank_sup_span_singleton_eq_add_one {U : Submodule K E} {u : E} (hu : u ∉ U) :
    Module.rank K (U ⊔ K ∙ u : Submodule K E) = Module.rank K U + 1 := by
  by_cases hU : FiniteDimensional K U
  · rw [← Module.finrank_eq_rank, finrank_sup_span_singleton_eq_add_one hu, Nat.cast_add_one,
      Module.finrank_eq_rank]
  · have hU' : Cardinal.aleph0 ≤ Module.rank K U := by
      rwa [← not_lt, Module.rank_lt_aleph0_iff]
    refine le_antisymm ((Submodule.rank_add_le_rank_add_rank U (K ∙ u)).trans ?_) ?_
    · gcongr
      exact (rank_span_le _).trans (Cardinal.mk_singleton u).le
    · rw [Cardinal.add_one_eq hU']
      exact Submodule.rank_mono le_sup_left

/-- If an increasing family `V` and a decreasing family `W` of `k` subspaces satisfy
`dim (V l ⊓ W j) ≥ l - j + 1` for `j ≤ l`, then some `k`-dimensional subspace `U`, contained in
the largest `V j`, meets each `V j` in dimension at least `j + 1` and each `W j` in dimension at
least `k - j`. -/
theorem exists_submodule_le_finrank_inf : ∀ {k : ℕ} {V W : Fin k → Submodule K E},
    (hV : Monotone V) → (hW : Antitone W) →
    (h : ∀ j l : Fin k, j ≤ l → (l : ℕ) - j + 1 ≤ finrank K (V l ⊓ W j : Submodule K E)) →
    ∃ U : Submodule K E, FiniteDimensional K U ∧ finrank K U = k ∧ U ≤ ⨆ j, V j ∧
      ∀ j : Fin k, (j : ℕ) + 1 ≤ finrank K (U ⊓ V j : Submodule K E) ∧
        k - j ≤ finrank K (U ⊓ W j : Submodule K E)
  | 0, _, _, _, _, _ => ⟨⊥, inferInstance, by simp, bot_le, fun j ↦ j.elim0⟩
  | k + 1, V, W, hV, hW, h => by
    classical
    obtain ⟨U, _, hU, hUV, hUj⟩ := exists_submodule_le_finrank_inf (V := V ∘ Fin.castSucc)
      (W := W ∘ Fin.castSucc) (hV.comp Fin.strictMono_castSucc.monotone)
      (hW.comp_monotone Fin.strictMono_castSucc.monotone) fun j l hjl ↦ by
        simpa using h _ _ (Fin.castSucc_le_castSucc_iff.2 hjl)
    have hUlast : U ≤ V (Fin.last k) := hUV.trans (iSup_le fun j ↦ hV (Fin.le_last _))
    have hUW (j : Fin (k + 1)) : k - j ≤ finrank K (U ⊓ W j : Submodule K E) :=
      Fin.lastCases (by simp) (fun j ↦ by simpa using (hUj j).2) j
    have hS (j : Fin (k + 1)) :
        k + 1 - j ≤ finrank K (V (Fin.last k) ⊓ W j : Submodule K E) := by
      have := h j (Fin.last k) (Fin.le_last j)
      simp only [Fin.val_last] at this
      omega
    -- The largest index `m` at which `V (last) ⊓ W m` is not contained in `U`.
    obtain ⟨m, hm, hmax⟩ :=
      (Finset.univ.filter fun j ↦ ¬ V (Fin.last k) ⊓ W j ≤ U).exists_max_image id
        ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hle ↦ by
          have h1 := Submodule.finrank_mono hle
          have h2 := hS 0
          simp only [Fin.val_zero] at h2
          omega⟩⟩
    obtain ⟨u, ⟨huV, huW⟩, huU⟩ := not_le_iff_exists_mem_notMem.1 (Finset.mem_filter.1 hm).2
    have hU'V : U ⊔ K ∙ u ≤ V (Fin.last k) :=
      sup_le hUlast ((Submodule.span_singleton_le_iff_mem _ _).2 huV)
    have hU' : finrank K (U ⊔ K ∙ u : Submodule K E) = k + 1 := by
      rw [finrank_sup_span_singleton_eq_add_one huU, hU]
    refine ⟨U ⊔ K ∙ u, inferInstance, hU', hU'V.trans (le_iSup V _), fun j ↦ ⟨?_, ?_⟩⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [inf_eq_left.2 hU'V, hU', Fin.val_last]
      · simpa using (hUj j).1.trans (Submodule.finrank_mono (inf_le_inf_right _ le_sup_left))
    · by_cases hjm : j ≤ m
      · have hlt : U ⊓ W j < (U ⊔ K ∙ u) ⊓ W j :=
          lt_iff_le_and_exists_mem_notMem.2 ⟨inf_le_inf_right _ le_sup_left, u,
            Submodule.mem_inf.2 ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self u),
              hW hjm huW⟩, fun h' ↦ huU (Submodule.mem_inf.1 h').1⟩
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := hUW j
        have := j.isLt
        omega
      · have hSU : V (Fin.last k) ⊓ W j ≤ U := by
          by_contra hcon
          exact hjm (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩))
        exact (hS j).trans (Submodule.finrank_mono (le_inf (hSU.trans le_sup_left) inf_le_right))

/-- A finite family of vectors in a torsion-free module over a domain with strong rank condition
containing at least one nonzero vector spans a submodule of positive `finrank`. -/
theorem finrank_span_range_pos_of_ne_zero {K V ι : Type*} [Ring K] [StrongRankCondition K]
    [IsDomain K] [AddCommGroup V] [Module K V] [Module.IsTorsionFree K V] [Finite ι]
    {v : ι → V} {i : ι} (hi : v i ≠ 0) :
    0 < finrank K (Submodule.span K (Set.range v)) := by
  have : Module.Finite K (Submodule.span K (Set.range v)) :=
    Module.Finite.span_of_finite K (Set.finite_range v)
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩, fun h ↦ hi (congrArg Subtype.val h)⟩

end TauCeti

end
