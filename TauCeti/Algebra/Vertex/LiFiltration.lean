/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.CTwo.Basic
public import TauCeti.Algebra.Vertex.Module.Pullback
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Vertex.Module.Identities

/-!
# The Li filtration of a weak module

Let `M` be a weak module of a formal vertex algebra `V`. For `p : ℤ`, let `E_p(M)` be the span of
the vectors `u¹₍₋₁₋ₖ₁₎ ⋯ uʳ₍₋₁₋ₖᵣ₎ x` with `uⁱ ∈ V`, `x ∈ M`, `kᵢ ≥ 0` and `k₁ + ⋯ + kᵣ ≥ p`. This
is Li's decreasing filtration of `M`. It uses all states, with no grading and no conformal vector.
Taking the empty word gives `E_p(M) = M` for `p ≤ 0`. The filtration of `V` itself is that of its
adjoint module, which is defined when `V` has no additive torsion (`HasUniqueDiv V`).

For `u ∈ E_r(V)` and `x ∈ E_s(M)`, the vector `u₍ₙ₎ x` lies in `E_{r+s-n-1}(M)` for every `n : ℤ`,
and even in `E_{r+s-n}(M)` for `n ≥ 0`. So on the associated graded space the `(-1)`-product has
degree `0`, the translation operator has degree `1`, and the `n`-th product with `n ≥ 0` has degree
`-n`. The `(-1)`-product is moreover commutative and associative modulo the next step of the
filtration. The results about `E_r(V)` assume `HasUniqueDiv V`; the case of an arbitrary state
`u`, where `r = 0`, needs no such assumption. If `M` is a `ℚ`-module, then `E₁(M)` is the subspace
`C₂(M)`.

## Main definitions

* `TauCeti.FormalVertexAxioms.WeakModule.liFiltration`: the submodule `E_p(M)`, for `p : ℤ`.

## Main results

* `TauCeti.FormalVertexAxioms.WeakModule.liFiltration_le_of_forall_mem`: `E` is the smallest
  decreasing family of submodules with `E₀(M) = M` on which every mode `u₍₋₁₋ₖ₎` with `k ≥ 0` raises
  the degree by `k`.
* `TauCeti.FormalVertexAxioms.WeakModule.ncoeff_field_apply_mem_liFiltration_add` and
  `TauCeti.FormalVertexAxioms.WeakModule.ncoeff_field_apply_mem_liFiltration_add_of_nonneg`: the
  two estimates for the modes `u₍ₙ₎` with `u ∈ E_r(V)`.
* `TauCeti.FormalVertexAxioms.translation_apply_mem_liFiltration`: `T E_p(V) ⊆ E_{p+1}(V)`.
* `TauCeti.FormalVertexAxioms.WeakModule.liFiltration_one`: `E₁(M) = C₂(M)` if `M` is a
  `ℚ`-module.
* `TauCeti.FormalVertexAxioms.WeakModule.liFiltration_eq_span`: for `p ≥ 1`, `E_p(M)` is spanned by
  the vectors `u₍₋₂₋ᵢ₎ x` with `x ∈ E_{p-1-i}(M)`.
* `TauCeti.FormalVertexAxioms.WeakModule.ncoeff_neg_one_field_apply_assoc_mem_liFiltration` and
  `TauCeti.FormalVertexAxioms.ncoeff_neg_one_field_apply_comm_mem_liFiltration`: the `(-1)`-product
  is associative and commutative modulo the next step of the filtration.
* `TauCeti.FormalVertexAxioms.WeakModule.lie_ncoeff_field_apply_mem_liFiltration`: the degree of a
  commutator of two modes.
* `TauCeti.FormalVertexAxioms.WeakModule.Hom.map_liFiltration_le` and
  `TauCeti.FormalVertexAxioms.Hom.map_liFiltration_le`: morphisms of weak modules and of vertex
  algebras preserve the filtration.

## References

* H. Li, *Abelianizing vertex algebras*, Comm. Math. Phys. 259 (2005), 391–411, §2 and §4.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V W M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

namespace WeakModule

variable {A : FormalVertexAxioms R V} (B : A.WeakModule M)

/-! ### Definition and universal property -/

/-- The **Li filtration** of a weak module `M`: the submodule `E_p(M)` spanned by the vectors
`u¹₍₋₁₋ₖ₁₎ ⋯ uʳ₍₋₁₋ₖᵣ₎ x` with `k₁ + ⋯ + kᵣ ≥ p`. The word is given as the list of the pairs
`(uⁱ, kᵢ)`. -/
def liFiltration (p : ℤ) : Submodule R M :=
  Submodule.span R {y | ∃ (l : List (V × ℕ)) (x : M), p ≤ (l.map Prod.snd).sum ∧
    (l.map fun w ↦ (B.field w.1)[[-1 - w.2]]).prod x = y}

/-- `E_p(M)` is the span of the vectors `u¹₍₋₁₋ₖ₁₎ ⋯ uʳ₍₋₁₋ₖᵣ₎ x` with `k₁ + ⋯ + kᵣ ≥ p`. -/
theorem liFiltration_def (p : ℤ) :
    B.liFiltration p = Submodule.span R {y | ∃ (l : List (V × ℕ)) (x : M),
      p ≤ (l.map Prod.snd).sum ∧ (l.map fun w ↦ (B.field w.1)[[-1 - w.2]]).prod x = y} := (rfl)

/-- The word `u¹₍₋₁₋ₖ₁₎ ⋯ uʳ₍₋₁₋ₖᵣ₎ x` lies in `E_p(M)` for `p ≤ k₁ + ⋯ + kᵣ`. -/
theorem list_prod_apply_mem_liFiltration (l : List (V × ℕ)) (x : M) {p : ℤ}
    (hp : p ≤ (l.map Prod.snd).sum) :
    (l.map fun w ↦ (B.field w.1)[[-1 - w.2]]).prod x ∈ B.liFiltration p :=
  Submodule.subset_span ⟨l, x, hp, rfl⟩

/-- `E_p(M)` is the smallest submodule containing the words `u¹₍₋₁₋ₖ₁₎ ⋯ uʳ₍₋₁₋ₖᵣ₎ x` with
`k₁ + ⋯ + kᵣ ≥ p`. -/
theorem liFiltration_le_iff {p : ℤ} {P : Submodule R M} :
    B.liFiltration p ≤ P ↔ ∀ (l : List (V × ℕ)) (x : M), p ≤ (l.map Prod.snd).sum →
      (l.map fun w ↦ (B.field w.1)[[-1 - w.2]]).prod x ∈ P := by
  rw [liFiltration_def, Submodule.span_le]
  exact ⟨fun h l x hl ↦ h ⟨l, x, hl, rfl⟩, fun h _ ⟨l, x, hl, hx⟩ ↦ hx ▸ h l x hl⟩

/-- A vector lies in `E_p(M)` if and only if it lies in every submodule containing the words
`u¹₍₋₁₋ₖ₁₎ ⋯ uʳ₍₋₁₋ₖᵣ₎ x` with `k₁ + ⋯ + kᵣ ≥ p`. -/
theorem mem_liFiltration_iff {p : ℤ} {y : M} :
    y ∈ B.liFiltration p ↔ ∀ P : Submodule R M, (∀ (l : List (V × ℕ)) (x : M),
      p ≤ (l.map Prod.snd).sum → (l.map fun w ↦ (B.field w.1)[[-1 - w.2]]).prod x ∈ P) → y ∈ P :=
  ⟨fun hy _ hP ↦ B.liFiltration_le_iff.2 hP hy,
    fun h ↦ h _ fun l x hl ↦ B.list_prod_apply_mem_liFiltration l x hl⟩

/-- The Li filtration is decreasing. -/
theorem liFiltration_antitone : Antitone B.liFiltration := fun _ _ hpq ↦
  B.liFiltration_le_iff.2 fun l x hl ↦ B.list_prod_apply_mem_liFiltration l x (hpq.trans hl)

/-- `E_p(M) = M` for `p ≤ 0`. -/
@[simp]
theorem liFiltration_of_nonpos {p : ℤ} (hp : p ≤ 0) : B.liFiltration p = ⊤ :=
  eq_top_iff.2 fun x _ ↦ by
    simpa only [List.map_nil, List.prod_nil, one_apply_eq_self] using
      B.list_prod_apply_mem_liFiltration [] x (p := p) (by simpa using hp)

/-- The mode `u₍₋₁₋ₖ₎` with `k ≥ 0` maps `E_s(M)` into `E_{s+k}(M)`. -/
theorem ncoeff_neg_one_sub_field_apply_mem_liFiltration (u : V) (k : ℕ) {s : ℤ} {x : M}
    (hx : x ∈ B.liFiltration s) : ((B.field u)[[-1 - k]]) x ∈ B.liFiltration (s + k) := by
  suffices h : B.liFiltration s ≤ (B.liFiltration (s + k)).comap ((B.field u)[[-1 - k]]) from
    Submodule.mem_comap.1 (h hx)
  refine B.liFiltration_le_iff.2 fun l x hl ↦ ?_
  have h := B.list_prod_apply_mem_liFiltration ((u, k) :: l) x (p := s + k) (by
    rw [List.map_cons, List.sum_cons, Nat.cast_add]
    omega)
  simpa only [Submodule.mem_comap, List.map_cons, List.prod_cons, mul_apply_eq_comp] using h

/-- The Li filtration is contained in every decreasing family `Q` of submodules with `Q 0 = M` such
that every mode `u₍₋₁₋ₖ₎` with `k ≥ 0` maps `Q s` into `Q (s + k)`. -/
theorem liFiltration_le_of_forall_mem {Q : ℤ → Submodule R M} (hQ : Antitone Q) (h₀ : Q 0 = ⊤)
    (h : ∀ (u : V) (k : ℕ) (s : ℤ), ∀ x ∈ Q s, ((B.field u)[[-1 - k]]) x ∈ Q (s + k)) (p : ℤ) :
    B.liFiltration p ≤ Q p := by
  refine B.liFiltration_le_iff.2 fun l x hl ↦ hQ hl ?_
  clear hl
  induction l with
  | nil => simp [h₀]
  | cons w l ih => simpa [add_comm] using h w.1 w.2 _ _ ih

/-! ### Mode estimates for all states -/

/-- A mode `u₍ₙ₎` with `n ≥ 0` maps `E_s(M)` into `E_{s-n}(M)`. -/
theorem ncoeff_field_apply_mem_liFiltration_of_nonneg (u : V) {n : ℤ} (hn : 0 ≤ n) {s : ℤ} {x : M}
    (hx : x ∈ B.liFiltration s) : ((B.field u)[[n]]) x ∈ B.liFiltration (s - n) := by
  -- Vectors `x` of `E_s(M)` such that every nonnegative mode maps `x` as claimed.
  let Q (s : ℤ) : Submodule R M := B.liFiltration s ⊓
    ⨅ (u : V) (n : ℕ), (B.liFiltration (s - n)).comap ((B.field u)[[(n : ℤ)]])
  have hmem {s : ℤ} {x : M} : x ∈ Q s ↔ x ∈ B.liFiltration s ∧
      ∀ (u : V) (n : ℕ), ((B.field u)[[(n : ℤ)]]) x ∈ B.liFiltration (s - n) := by
    simp [Q]
  suffices h : B.liFiltration s ≤ Q s by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact (hmem.1 (h hx)).2 u n
  refine B.liFiltration_le_of_forall_mem (fun s t hst x hx ↦ hmem.2
    ⟨B.liFiltration_antitone hst (hmem.1 hx).1, fun u n ↦
      B.liFiltration_antitone (by omega) ((hmem.1 hx).2 u n)⟩)
    (eq_top_iff.2 fun x _ ↦ hmem.2 ⟨by simp, fun u n ↦ by simp⟩) (fun v k s x hx ↦ ?_) s
  obtain ⟨hx, hxn⟩ := hmem.1 hx
  refine hmem.2 ⟨B.ncoeff_neg_one_sub_field_apply_mem_liFiltration v k hx, fun u n ↦ ?_⟩
  -- `u₍ₙ₎ v₍₋₁₋ₖ₎ x = v₍₋₁₋ₖ₎ u₍ₙ₎ x + ∑ᵢ (n choose i) (u₍ᵢ₎ v)₍ₙ₋₁₋ₖ₋ᵢ₎ x`.
  rw [sub_eq_iff_eq_add.1 (B.ncoeff_field_comp_apply_sub_eq_finsum u v x n (-1 - k))]
  refine add_mem (finsum_induction (· ∈ B.liFiltration (s + k - n)) (zero_mem _)
    (fun _ _ ↦ add_mem) fun i ↦ zsmul_mem ?_ _) (B.liFiltration_antitone (by omega)
      (B.ncoeff_neg_one_sub_field_apply_mem_liFiltration v k (hxn u n)))
  generalize ((A.field u)[[(i : ℤ)]]) v = w
  rcases le_or_gt 0 ((n : ℤ) + (-1 - k) - i) with hj | hj
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hj
    rw [hj]
    exact B.liFiltration_antitone (by omega) (hxn w j)
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (n : ℤ) + (-1 - k) - i = -1 - j :=
      ⟨(-1 - ((n : ℤ) + (-1 - k) - i)).toNat, by omega⟩
    rw [hj]
    exact B.liFiltration_antitone (by omega)
      (B.ncoeff_neg_one_sub_field_apply_mem_liFiltration w j hx)

/-- A mode `u₍ₙ₎` maps `E_s(M)` into `E_{s-n-1}(M)`, for every `n : ℤ`. -/
theorem ncoeff_field_apply_mem_liFiltration (u : V) (n : ℤ) {s : ℤ} {x : M}
    (hx : x ∈ B.liFiltration s) : ((B.field u)[[n]]) x ∈ B.liFiltration (s - n - 1) := by
  rcases le_or_gt 0 n with hn | hn
  · exact B.liFiltration_antitone (by omega)
      (B.ncoeff_field_apply_mem_liFiltration_of_nonneg u hn hx)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -1 - k := ⟨(-1 - n).toNat, by omega⟩
    exact B.liFiltration_antitone (by omega)
      (B.ncoeff_neg_one_sub_field_apply_mem_liFiltration u k hx)

/-! ### Generation by strictly negative modes -/

/-- For `p ≥ 1`, the submodule `E_p(M)` is spanned by the vectors `u₍₋₂₋ᵢ₎ x` with `i ≥ 0` and
`x ∈ E_{p-1-i}(M)`. -/
theorem liFiltration_eq_span {p : ℤ} (hp : 1 ≤ p) :
    B.liFiltration p = Submodule.span R {y | ∃ (u : V) (i : ℕ),
      ∃ x ∈ B.liFiltration (p - 1 - i), ((B.field u)[[-2 - i]]) x = y} := by
  -- `S p` is the span on the right-hand side.
  let S (p : ℤ) : Submodule R M := Submodule.span R {y | ∃ (u : V) (i : ℕ),
    ∃ x ∈ B.liFiltration (p - 1 - i), ((B.field u)[[-2 - i]]) x = y}
  have hS {p : ℤ} (u : V) (i : ℕ) {x : M} (hx : x ∈ B.liFiltration (p - 1 - i)) {n : ℤ}
      (hn : n = -2 - i) : ((B.field u)[[n]]) x ∈ S p :=
    Submodule.subset_span ⟨u, i, x, hx, by rw [hn]⟩
  have hS_anti : Antitone S := fun p q hpq ↦ Submodule.span_mono fun _ ⟨u, i, x, hx, h⟩ ↦
    ⟨u, i, x, B.liFiltration_antitone (by omega) hx, h⟩
  -- The modes `u₍₋₁₎` preserve `S p`.
  have hS_neg_one (p : ℤ) (u : V) : S p ≤ (S p).comap ((B.field u)[[-1]]) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, i, x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap,
      sub_eq_iff_eq_add.1 (B.ncoeff_field_comp_apply_sub_eq_finsum u v x (-1) (-2 - i))]
    refine add_mem (finsum_induction (· ∈ S p) (zero_mem _) (fun _ _ ↦ add_mem) fun j ↦
      zsmul_mem (hS _ (i + j + 1) (B.liFiltration_antitone (by omega) hx) (by push_cast; ring)) _)
      (hS v i ?_ rfl)
    simpa using B.ncoeff_field_apply_mem_liFiltration u (-1) hx
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · suffices h : B.liFiltration p ≤ B.liFiltration p ⊓ (if 1 ≤ p then S p else ⊤) by
      simpa [hp] using h
    refine B.liFiltration_le_of_forall_mem
      (Q := fun p ↦ B.liFiltration p ⊓ (if 1 ≤ p then S p else ⊤)) (fun s t hst ↦
        inf_le_inf (B.liFiltration_antitone hst) ?_) (by simp) (fun u k s x hx ↦ ?_) p
    · split_ifs with ht hs hs
      · exact hS_anti hst
      · exact le_top
      · omega
      · exact le_rfl
    obtain ⟨hx, hxS⟩ := Submodule.mem_inf.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · exact B.ncoeff_neg_one_sub_field_apply_mem_liFiltration u k hx
    · split_ifs with hs
      · obtain _ | k := k
        · have hs' : 1 ≤ s := by simpa using hs
          have hx' : x ∈ S s := by simpa [hs'] using hxS
          simpa using hS_neg_one s u hx'
        · exact hS u k (B.liFiltration_antitone (by push_cast; omega) hx) (by push_cast; ring)
      · exact Submodule.mem_top
  · rintro _ ⟨u, i, x, hx, rfl⟩
    exact B.liFiltration_antitone (by omega) (B.ncoeff_field_apply_mem_liFiltration u _ hx)

/-- `C₂(M) ⊆ E₁(M)`, over any commutative ring. -/
theorem cTwoSpan_le_liFiltration_one : B.cTwoSpan ≤ B.liFiltration 1 :=
  B.cTwoSpan_le_iff.2 fun u x ↦ by
    simpa using B.ncoeff_field_apply_mem_liFiltration u (-2) (s := 0) (x := x) (by simp)

/-- If `M` is a `ℚ`-module, then `E₁(M) = C₂(M)`. -/
@[simp]
theorem liFiltration_one [Module ℚ M] : B.liFiltration 1 = B.cTwoSpan := by
  refine le_antisymm ?_ B.cTwoSpan_le_liFiltration_one
  rw [B.liFiltration_eq_span le_rfl, Submodule.span_le]
  rintro _ ⟨u, i, x, -, rfl⟩
  exact B.ncoeff_field_apply_mem_cTwoSpan u x (by omega)

/-! ### Morphisms -/

namespace Hom

variable {B} {C : A.WeakModule N}

/-- A morphism of weak modules maps `E_p(M)` into `E_p(N)`. -/
theorem map_liFiltration_le (f : Hom B C) (p : ℤ) :
    (B.liFiltration p).map (f : M →ₗ[R] N) ≤ C.liFiltration p :=
  Submodule.map_le_iff_le_comap.2 <| B.liFiltration_le_of_forall_mem
    (Q := fun p ↦ (C.liFiltration p).comap (f : M →ₗ[R] N))
    (fun _ _ h ↦ Submodule.comap_mono (C.liFiltration_antitone h)) (by simp)
    (fun u k s x hx ↦ by
      simpa using C.ncoeff_neg_one_sub_field_apply_mem_liFiltration u k
        (Submodule.mem_comap.1 hx)) p

/-- A surjective morphism of weak modules maps `E_p(M)` onto `E_p(N)`. -/
theorem map_liFiltration_of_surjective (f : Hom B C) (hf : Function.Surjective f) (p : ℤ) :
    (B.liFiltration p).map (f : M →ₗ[R] N) = C.liFiltration p := by
  refine (f.map_liFiltration_le p).antisymm <| C.liFiltration_le_of_forall_mem
    (Q := fun p ↦ (B.liFiltration p).map (f : M →ₗ[R] N))
    (fun _ _ h ↦ Submodule.map_mono (B.liFiltration_antitone h))
    (by simpa [LinearMap.range_eq_top] using hf) ?_ p
  intro u k s y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨_, B.ncoeff_neg_one_sub_field_apply_mem_liFiltration u k hx, by simp⟩

end Hom

section Pullback

variable {C : FormalVertexAxioms R W}

/-- Restricting a weak module along a morphism of vertex algebras shrinks its Li filtration. -/
theorem liFiltration_pullback_le (B : C.WeakModule M) (f : A.Hom C) (p : ℤ) :
    (B.pullback f).liFiltration p ≤ B.liFiltration p :=
  (B.pullback f).liFiltration_le_of_forall_mem B.liFiltration_antitone (by simp)
    (fun u k s x hx ↦ by
      simpa using B.ncoeff_neg_one_sub_field_apply_mem_liFiltration (f u) k hx) p

/-- Restricting a weak module along a surjective morphism of vertex algebras does not change its Li
filtration. -/
theorem liFiltration_pullback_of_surjective (B : C.WeakModule M) (f : A.Hom C)
    (hf : Function.Surjective f) (p : ℤ) :
    (B.pullback f).liFiltration p = B.liFiltration p := by
  refine (B.liFiltration_pullback_le f p).antisymm <|
    B.liFiltration_le_of_forall_mem (B.pullback f).liFiltration_antitone (by simp)
      (fun w k s x hx ↦ ?_) p
  obtain ⟨u, rfl⟩ := hf w
  simpa using (B.pullback f).ncoeff_neg_one_sub_field_apply_mem_liFiltration u k hx

end Pullback

/-! ### Mode estimates for states in the filtration of `V` -/

section HasUniqueDiv

variable [HasUniqueDiv V]

/-- The two mode estimates for a state in `E_r(V)`, proved together. -/
private theorem ncoeff_field_apply_mem_liFiltration_add_and {r : ℤ} {u : V}
    (hu : u ∈ A.adjointWeakModule.liFiltration r) (n : ℤ) {s : ℤ} {x : M}
    (hx : x ∈ B.liFiltration s) :
    ((B.field u)[[n]]) x ∈ B.liFiltration (r + s - n - 1) ∧
      (0 ≤ n → ((B.field u)[[n]]) x ∈ B.liFiltration (r + s - n)) := by
  -- The evaluation `u ↦ u₍ₙ₎ x`, as a linear map.
  let e (n : ℤ) (x : M) : V →ₗ[R] M :=
    LinearMap.applyₗ x ∘ₗ LinearMap.proj n ∘ₗ VertexOperator.ncoeff ∘ₗ B.field
  let Q (r : ℤ) : Submodule R V := ⨅ (s : ℤ) (x : B.liFiltration s) (n : ℤ),
    (B.liFiltration (r + s - n - 1)).comap (e n x) ⊓
      ⨅ _ : 0 ≤ n, (B.liFiltration (r + s - n)).comap (e n x)
  have hmem {r : ℤ} {u : V} : u ∈ Q r ↔ ∀ (s : ℤ), ∀ x ∈ B.liFiltration s, ∀ n : ℤ,
      ((B.field u)[[n]]) x ∈ B.liFiltration (r + s - n - 1) ∧
        (0 ≤ n → ((B.field u)[[n]]) x ∈ B.liFiltration (r + s - n)) := by
    simp [Q, e]
  suffices h : A.adjointWeakModule.liFiltration r ≤ Q r from hmem.1 (h hu) s x hx n
  refine A.adjointWeakModule.liFiltration_le_of_forall_mem (Q := Q) (fun r t hrt u hu ↦ hmem.2
    fun s x hx n ↦ ⟨B.liFiltration_antitone (by omega) (hmem.1 hu s x hx n).1, fun hn ↦
      B.liFiltration_antitone (by omega) ((hmem.1 hu s x hx n).2 hn)⟩)
    (eq_top_iff.2 fun u _ ↦ hmem.2 fun s x hx n ↦
      ⟨by simpa using B.ncoeff_field_apply_mem_liFiltration u n hx, fun hn ↦ by
        simpa using B.ncoeff_field_apply_mem_liFiltration_of_nonneg u hn hx⟩)
    (fun a k r b hb ↦ hmem.2 fun s x hx n ↦ ?_) r
  replace hb := hmem.1 hb
  rw [adjointWeakModule_field]
  -- In `(a₍₋₁₋ₖ₎ b)₍ₙ₎ x = ∑ᵢ cᵢ (a₍₋₁₋ₖ₋ᵢ₎ b₍ₙ₊ᵢ₎ x ± b₍ₙ₋₁₋ₖ₋ᵢ₎ a₍ᵢ₎ x)`, with integer
  -- coefficients `cᵢ`, the second term always satisfies the stronger bound.
  have key (q : ℤ) (hq : q ≤ r + k + s - n)
      (h : ∀ i : ℕ, ((B.field b)[[n + i]]) x ∈ B.liFiltration (q - k - i)) :
      ((B.field (((A.field a)[[-1 - k]]) b))[[n]]) x ∈ B.liFiltration q := by
    rw [B.ncoeff_field_ncoeff_apply_apply_eq_finsum]
    refine finsum_induction (· ∈ B.liFiltration q) (zero_mem _) (fun _ _ ↦ add_mem) fun i ↦
      zsmul_mem (sub_mem ?_ (zsmul_mem ?_ _)) _
    · rw [show (-1 - k - i : ℤ) = -1 - ((k + i : ℕ) : ℤ) by push_cast; ring]
      exact B.liFiltration_antitone (by omega)
        (B.ncoeff_neg_one_sub_field_apply_mem_liFiltration a (k + i) (h i))
    · exact B.liFiltration_antitone (by omega)
        (hb _ _ (B.ncoeff_field_apply_mem_liFiltration_of_nonneg a (Int.natCast_nonneg i) hx) _).1
  exact ⟨key _ (by omega) fun i ↦ B.liFiltration_antitone (by omega) (hb s x hx (n + i)).1,
    fun hn ↦ key _ (by omega) fun i ↦
      B.liFiltration_antitone (by omega) ((hb s x hx (n + i)).2 (by omega))⟩

/-- If `u ∈ E_r(V)` and `x ∈ E_s(M)`, then `u₍ₙ₎ x ∈ E_{r+s-n-1}(M)` for every `n : ℤ`. -/
theorem ncoeff_field_apply_mem_liFiltration_add {r s : ℤ} {u : V} {x : M}
    (hu : u ∈ A.adjointWeakModule.liFiltration r) (hx : x ∈ B.liFiltration s) (n : ℤ) :
    ((B.field u)[[n]]) x ∈ B.liFiltration (r + s - n - 1) :=
  (B.ncoeff_field_apply_mem_liFiltration_add_and hu n hx).1

/-- If `u ∈ E_r(V)`, `x ∈ E_s(M)` and `n ≥ 0`, then `u₍ₙ₎ x ∈ E_{r+s-n}(M)`. -/
theorem ncoeff_field_apply_mem_liFiltration_add_of_nonneg {r s : ℤ} {u : V} {x : M}
    (hu : u ∈ A.adjointWeakModule.liFiltration r) (hx : x ∈ B.liFiltration s) {n : ℤ}
    (hn : 0 ≤ n) : ((B.field u)[[n]]) x ∈ B.liFiltration (r + s - n) :=
  (B.ncoeff_field_apply_mem_liFiltration_add_and hu n hx).2 hn

/-! ### The `(-1)`-product modulo the next step -/

/-- The `(-1)`-product is associative modulo the next step of the Li filtration: for `a ∈ E_r(V)`,
`b ∈ E_s(V)` and `x ∈ E_t(M)`, the vectors `(a₍₋₁₎ b)₍₋₁₎ x` and `a₍₋₁₎ (b₍₋₁₎ x)` of
`E_{r+s+t}(M)` agree modulo `E_{r+s+t+1}(M)`. -/
theorem ncoeff_neg_one_field_apply_assoc_mem_liFiltration {r s t : ℤ} {a b : V} {x : M}
    (ha : a ∈ A.adjointWeakModule.liFiltration r) (hb : b ∈ A.adjointWeakModule.liFiltration s)
    (hx : x ∈ B.liFiltration t) :
    ((B.field (((A.field a)[[-1]]) b))[[-1]]) x - ((B.field a)[[-1]]) (((B.field b)[[-1]]) x) ∈
      B.liFiltration (r + s + t + 1) := by
  rw [B.ncoeff_field_ncoeff_apply_apply_eq_finsum]
  have hfin := VertexOperator.hasFiniteSupport_jacobi_rhs B.field a b x 0 (-1) (-1)
  simp only [zero_add] at hfin
  rw [finsum_eq_sum_of_support_subset (s := insert 0 hfin.toFinset) _ (by simp),
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), add_sub_right_comm]
  -- Only the summand `a₍₋₁₎ (b₍₋₁₎ x)` need not lie in the next step.
  refine add_mem ?_ (sum_mem fun i hi ↦ zsmul_mem (sub_mem ?_ (zsmul_mem ?_ _)) _)
  · have h := B.ncoeff_field_apply_mem_liFiltration_add hb
      (B.ncoeff_field_apply_mem_liFiltration_add_of_nonneg ha hx le_rfl) (-2)
    simpa using B.liFiltration_antitone (by omega) h
  · have hi : 1 ≤ i := Nat.one_le_iff_ne_zero.2 (Finset.ne_of_mem_erase hi)
    exact B.liFiltration_antitone (by omega) (B.ncoeff_field_apply_mem_liFiltration_add ha
      (B.ncoeff_field_apply_mem_liFiltration_add_of_nonneg hb hx (by omega)) _)
  · exact B.liFiltration_antitone (by omega) (B.ncoeff_field_apply_mem_liFiltration_add hb
      (B.ncoeff_field_apply_mem_liFiltration_add_of_nonneg ha hx (Int.natCast_nonneg i)) _)

/-- The commutator of two modes: if `a ∈ E_r(V)`, `b ∈ E_s(V)` and `x ∈ E_t(M)`, then
`[a₍ₘ₎, b₍ₙ₎] x ∈ E_{r+s+t-m-n-1}(M)`. For `m, n < 0` this is one step further than
`a₍ₘ₎ b₍ₙ₎ x` and `b₍ₙ₎ a₍ₘ₎ x`; in particular the `(-1)`-modes commute modulo the next step. -/
theorem lie_ncoeff_field_apply_mem_liFiltration {r s t : ℤ} {a b : V} {x : M}
    (ha : a ∈ A.adjointWeakModule.liFiltration r) (hb : b ∈ A.adjointWeakModule.liFiltration s)
    (hx : x ∈ B.liFiltration t) (m n : ℤ) :
    ⁅(B.field a)[[m]], (B.field b)[[n]]⁆ x ∈ B.liFiltration (r + s + t - m - n - 1) := by
  rw [Module.End.commutator_apply, B.ncoeff_field_comp_apply_sub_eq_finsum]
  refine finsum_induction (· ∈ B.liFiltration (r + s + t - m - n - 1)) (zero_mem _)
    (fun _ _ ↦ add_mem) fun i ↦ ?_
  have h := A.adjointWeakModule.ncoeff_field_apply_mem_liFiltration_add_of_nonneg ha hb
    (Int.natCast_nonneg i)
  rw [adjointWeakModule_field] at h
  exact zsmul_mem (B.liFiltration_antitone (by omega)
    (B.ncoeff_field_apply_mem_liFiltration_add h hx _)) _

end HasUniqueDiv

end WeakModule

/-! ### The Li filtration of a vertex algebra -/

variable (A : FormalVertexAxioms R V) [HasUniqueDiv V]

/-- The translation operator raises the Li filtration by one: `T E_p(V) ⊆ E_{p+1}(V)`. -/
theorem translation_apply_mem_liFiltration {p : ℤ} {a : V}
    (ha : a ∈ A.adjointWeakModule.liFiltration p) :
    A.translation a ∈ A.adjointWeakModule.liFiltration (p + 1) := by
  rw [A.translation_apply]
  have h := A.adjointWeakModule.ncoeff_field_apply_mem_liFiltration_add ha
    (s := 0) (x := A.vacuum) (by simp) (-2)
  rw [adjointWeakModule_field] at h
  exact A.adjointWeakModule.liFiltration_antitone (by omega) h

/-- The `(-1)`-product is commutative modulo the next step of the Li filtration: for `a ∈ E_r(V)`
and `b ∈ E_s(V)`, the vectors `a₍₋₁₎ b` and `b₍₋₁₎ a` of `E_{r+s}(V)` agree modulo
`E_{r+s+1}(V)`. -/
theorem ncoeff_neg_one_field_apply_comm_mem_liFiltration {r s : ℤ} {a b : V}
    (ha : a ∈ A.adjointWeakModule.liFiltration r) (hb : b ∈ A.adjointWeakModule.liFiltration s) :
    ((A.field a)[[-1]]) b - ((A.field b)[[-1]]) a ∈
      A.adjointWeakModule.liFiltration (r + s + 1) := by
  -- Apply the commutator estimate to the vacuum, using `a₍₋₁₎|0⟩ = a`.
  have h := A.adjointWeakModule.lie_ncoeff_field_apply_mem_liFiltration ha hb
    (t := 0) (x := A.vacuum) (by simp) (-1) (-1)
  simpa only [adjointWeakModule_field, Module.End.commutator_apply,
    ncoeff_neg_one_field_apply_vacuum, add_zero, sub_neg_eq_add, add_sub_cancel_right] using h

namespace Hom

variable {A} {C : FormalVertexAxioms R W} [HasUniqueDiv W]

/-- A morphism of vertex algebras maps `E_p(V)` into `E_p(W)`. -/
theorem map_liFiltration_le (f : A.Hom C) (p : ℤ) :
    (A.adjointWeakModule.liFiltration p).map (f : V →ₗ[R] W) ≤
      C.adjointWeakModule.liFiltration p := by
  rw [← f.toLinearMap_toAdjointPullback]
  exact (f.toAdjointPullback.map_liFiltration_le p).trans
    (C.adjointWeakModule.liFiltration_pullback_le f p)

/-- A surjective morphism of vertex algebras maps `E_p(V)` onto `E_p(W)`. -/
theorem map_liFiltration_of_surjective (f : A.Hom C) (hf : Function.Surjective f) (p : ℤ) :
    (A.adjointWeakModule.liFiltration p).map (f : V →ₗ[R] W) =
      C.adjointWeakModule.liFiltration p := by
  rw [← f.toLinearMap_toAdjointPullback,
    f.toAdjointPullback.map_liFiltration_of_surjective (by simpa using hf),
    C.adjointWeakModule.liFiltration_pullback_of_surjective f hf]

end Hom

end TauCeti.FormalVertexAxioms
