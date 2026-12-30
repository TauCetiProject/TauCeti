/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import TauCeti.LinearAlgebra.Projectivization.Collineation

import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Projectivization.Independence
import TauCeti.LinearAlgebra.Projectivization.MapEq

/-!
# The fundamental theorem of projective geometry

Let `V` and `W` be vector spaces over division rings `K` and `L`, with `3 ≤ Module.rank K V`.
A line-preserving map `f : ℙ K V → ℙ L W` (`Projectivization.PreservesLines f`) is induced by an
injective semilinear map `S : V →ₛₗ[σ] W` over a ring homomorphism `σ : K →+* L`
(`Projectivization.exists_semilinear_of_preservesLines`), in finite or infinite dimension.

When `f` is moreover surjective, both `σ` and `S` are bijective, yielding a ring equivalence
`σ : K ≃+* L` and a bijective semilinear map `S` inducing `f`
(`Projectivization.exists_ringEquiv_of_preservesLines`). When `L` is a field, the uniqueness half
from `TauCeti.LinearAlgebra.Projectivization.MapEq` determines `σ` uniquely
(`Projectivization.existsUnique_ringEquiv_of_preservesLines`). When `K = L` has a unique ring
endomorphism (in particular for `K = ℝ`, by `Real.RingHom.unique`), `f` is induced by a linear
equivalence (`Projectivization.exists_linearEquiv_of_preservesLines`).

The proof follows Faure's elementary basis-free argument: choose a representative `e'` of `f [e]`
for one nonzero `e ∈ V`, use incidence preservation on triangles to lift each `x ∉ K ∙ e` to the
unique representative `rawMap x` of `f [x]` such that `e' + rawMap x` represents `f [e + x]`, prove
additivity off `K ∙ e`, extend to `K ∙ e` by differences, and deduce semilinearity from the fact
that `fullMap` preserves projective lines.

## References

* C.-A. Faure, *An elementary proof of the fundamental theorem of projective geometry*,
  Geometriae Dedicata 90 (2002), 145–151.
* E. Artin, *Geometric Algebra*, Interscience, 1957, Chapter II, Theorem 2.26.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### Linear independence and incidence helpers -/

section Helpers

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

private lemma ne_zero_of_not_mem_span {e x : V} (hx : x ∉ K ∙ e) : x ≠ 0 := by
  rintro rfl
  exact hx (zero_mem _)

private lemma linearIndependent_pair_of_not_mem_span {e x : V} (he : e ≠ 0) (hx : x ∉ K ∙ e) :
    LinearIndependent K ![e, x] :=
  (LinearIndependent.pair_iff' he).2 fun a ha ↦ hx (ha ▸ Submodule.mem_span_singleton.2 ⟨a, rfl⟩)

private lemma not_mem_span_pair_left {e x y : V} (h : LinearIndependent K ![e, x, y]) :
    x ∉ K ∙ e := by
  intro hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have h0 : ∑ i : Fin 3, (![r, (-1 : K), (0 : K)] i) • (![e, r • e, y] i) = 0 := by
    simp [Fin.sum_univ_three]
  have := Fintype.linearIndependent_iff.1 h ![r, -1, 0] h0 1
  norm_num at this

private lemma not_mem_span_pair_right {e x y : V} (h : LinearIndependent K ![e, x, y]) :
    y ∉ K ∙ e := by
  intro hy
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have h0 : ∑ i : Fin 3, (![r, (0 : K), (-1 : K)] i) • (![e, x, r • e] i) = 0 := by
    simp [Fin.sum_univ_three]
  have := Fintype.linearIndependent_iff.1 h ![r, 0, -1] h0 2
  norm_num at this

private lemma exists_not_mem_span_of_rank_ge_three (hV : 3 ≤ Module.rank K V) (e : V) :
    ∃ z : V, z ∉ K ∙ e := by
  have h1 : (1 : Cardinal) < Module.rank K V :=
    lt_of_lt_of_le (by norm_cast : (1 : Cardinal) < (3 : ℕ)) hV
  have hle : Module.rank K (K ∙ e) ≤ 1 := by
    simpa [Cardinal.mk_singleton] using (rank_span_le (R := K) {e})
  obtain ⟨z, hz⟩ := Submodule.exists_smul_notMem_of_rank_lt (lt_of_le_of_lt hle h1)
  exact ⟨z, by simpa using hz 1 one_ne_zero⟩

private lemma exists_linearIndependent_triple_of_pair (hV : 3 ≤ Module.rank K V)
    {e x : V} (hex : LinearIndependent K ![e, x]) : ∃ z : V, LinearIndependent K ![e, x, z] := by
  have h2 : ((2 : ℕ) : Cardinal) < Module.rank K V :=
    lt_of_lt_of_le (by norm_cast : ((2 : ℕ) : Cardinal) < (3 : ℕ)) hV
  obtain ⟨z, hz⟩ := exists_linearIndependent_snoc_of_lt_rank hex h2
  have hsnoc : Fin.snoc ![e, x] z = ![e, x, z] := by
    ext i; fin_cases i <;> rfl
  exact ⟨z, hsnoc ▸ hz⟩

private lemma eq_of_triple {u v w : W} (h : LinearIndependent L ![u, v, w])
    {a b c a' b' c' : L} (heq : a • u + b • v + c • w = a' • u + b' • v + c' • w) :
    a = a' ∧ b = b' ∧ c = c' := by
  have h0 : ∑ i : Fin 3, (![a - a', b - b', c - c'] i) • (![u, v, w] i) = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_smul]
    calc a • u - a' • u + (b • v - b' • v) + (c • w - c' • w)
        = (a • u + b • v + c • w) - (a' • u + b' • v + c' • w) := by abel
      _ = 0 := sub_eq_zero.2 heq
  have hg := Fintype.linearIndependent_iff.1 h ![a - a', b - b', c - c'] h0
  exact ⟨sub_eq_zero.1 (hg 0), sub_eq_zero.1 (hg 1), sub_eq_zero.1 (hg 2)⟩

private lemma linearIndependent_triple_of_mem_span_not_mem {e x z w : V}
    (h : LinearIndependent K ![e, x, z]) (hw : w ∈ Submodule.span K {e, x}) (hwe : w ∉ K ∙ e) :
    LinearIndependent K ![e, w, z] := by
  obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.1 hw
  have hs : s ≠ 0 := by
    rintro rfl
    exact hwe (by simpa using Submodule.mem_span_singleton.2 ⟨r, rfl⟩)
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, smul_add] at hg
  have hlin : (g 0 + g 1 * r) • e + (g 1 * s) • x + g 2 • z =
      (0 : K) • e + (0 : K) • x + (0 : K) • z := by
    simp only [add_smul, mul_smul, zero_smul, add_zero]
    rw [← hg]; abel
  obtain ⟨h0, h1, h2⟩ := eq_of_triple h hlin
  have hg1 : g 1 = 0 := (mul_eq_zero.1 h1).resolve_right hs
  have hg0 : g 0 = 0 := by simpa [hg1] using h0
  intro i; fin_cases i <;> assumption

private lemma not_mem_span_of_linearIndependent_triple {e x z : V}
    (h : LinearIndependent K ![e, x, z]) : z ∉ Submodule.span K {e, x} := by
  intro hz
  obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.1 hz
  have hlin : r • e + s • x + (-1 : K) • z = (0 : K) • e + (0 : K) • x + (0 : K) • z := by
    rw [hrs]; simp
  have := (eq_of_triple h hlin).2.2
  norm_num at this

private lemma mem_span_of_not_linearIndependent_triple {e x y : V}
    (he : e ≠ 0) (hx : x ∉ K ∙ e) (hy : y ∉ K ∙ e)
    (h : ¬ LinearIndependent K ![e, x, y]) : y ∈ Submodule.span K {e, x} := by
  have hx0 : x ≠ 0 := ne_zero_of_not_mem_span hx
  have hy0 : y ≠ 0 := ne_zero_of_not_mem_span hy
  have hcol : IsCollinear {mk K e he, mk K x hx0, mk K y hy0} := by
    by_contra hnc
    exact h ((linearIndependent_iff_not_isCollinear_mk he hx0 hy0).2 hnc)
  have hne : mk K e he ≠ mk K x hx0 := by
    intro heq
    exact hx ((mk_eq_mk_iff_mem_span hx0 he).1 heq.symm)
  exact mem_span_of_isCollinear_mk hne hcol

private lemma mem_span_pair_iff_of_preservesLines {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {u v w : V} {hu : u ≠ 0} {hv : v ≠ 0} {hw : w ≠ 0}
    {u' v' w' : W} {hu' : u' ≠ 0} {hv' : v' ≠ 0} {hw' : w' ≠ 0}
    (hfu : mk L u' hu' = f (mk K u hu)) (hfv : mk L v' hv' = f (mk K v hv))
    (hfw : mk L w' hw' = f (mk K w hw)) :
    w' ∈ Submodule.span L {u', v'} ↔ w ∈ Submodule.span K {u, v} := by
  have h := (preservesLines_iff.1 hf) (mk K u hu) (mk K v hv) (mk K w hw)
  rw [← hfu, ← hfv, ← hfw] at h
  simp only [submodule_mk, ← Submodule.span_union, Set.singleton_union,
    Submodule.span_singleton_le_iff_mem] at h
  exact h.symm

private lemma linearIndependent_pair_of_preservesLines {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {u v : V} (huv : LinearIndependent K ![u, v])
    {u' v' : W} {hu' : u' ≠ 0} {hv' : v' ≠ 0}
    (hfu : mk L u' hu' = f (mk K u (huv.ne_zero 0)))
    (hfv : mk L v' hv' = f (mk K v (huv.ne_zero 1))) :
    LinearIndependent L ![u', v'] := by
  have hne_uv : mk K u (huv.ne_zero 0) ≠ mk K v (huv.ne_zero 1) := by
    intro heq
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K u v (huv.ne_zero 0) (huv.ne_zero 1)).1 heq
    exact one_ne_zero (huv.eq_of_pair (s := 1) (t := -c) (s' := 0) (t' := 0)
      (by simpa [sub_eq_add_neg] using sub_eq_zero.2 hc.symm)).1
  have hne : mk L u' hu' ≠ mk L v' hv' := by
    simpa only [hfu, hfv] using hf.injective.ne hne_uv
  have hind : Independent ![mk L u' hu', mk L v' hv'] := (independent_pair_iff_ne _ _).2 hne
  have hfun : (fun i : Fin 2 ↦ mk L (![u', v'] i) (by fin_cases i <;> assumption)) =
      ![mk L u' hu', mk L v' hv'] := by
    ext i; fin_cases i <;> rfl
  exact (independent_mk_iff (v := ![u', v']) (fun i ↦ by fin_cases i <;> assumption)).1
    (hfun ▸ hind)

private lemma linearIndependent_triple_of_preservesLines {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {u v w : V} (huvw : LinearIndependent K ![u, v, w])
    {u' v' w' : W} {hu' : u' ≠ 0} {hv' : v' ≠ 0} {hw' : w' ≠ 0}
    (hfu : mk L u' hu' = f (mk K u (huvw.ne_zero 0)))
    (hfv : mk L v' hv' = f (mk K v (huvw.ne_zero 1)))
    (hfw : mk L w' hw' = f (mk K w (huvw.ne_zero 2))) :
    LinearIndependent L ![u', v', w'] := by
  have hu : u ≠ 0 := huvw.ne_zero 0
  have hv : v ≠ 0 := huvw.ne_zero 1
  have hw : w ≠ 0 := huvw.ne_zero 2
  rw [linearIndependent_iff_not_isCollinear_mk hu' hv' hw', hfu, hfv, hfw,
    hf.isCollinear_triple_iff, ← linearIndependent_iff_not_isCollinear_mk hu hv hw]
  exact huvw

private lemma add_ne_zero_of_pair {a b : V} (hab : LinearIndependent K ![a, b]) : a + b ≠ 0 := by
  have := (LinearIndependent.pair_add_right_iff.2 hab).ne_zero 1
  simpa using this

private lemma exists_add_of_preservesLines {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {a b : V} (hab : LinearIndependent K ![a, b])
    {a' : W} (ha' : a' ≠ 0) (hfa : mk L a' ha' = f (mk K a (hab.ne_zero 0))) :
    ∃ (b' : W) (hb' : b' ≠ 0) (hab' : a' + b' ≠ 0),
      mk L b' hb' = f (mk K b (hab.ne_zero 1)) ∧
      mk L (a' + b') hab' = f (mk K (a + b) (add_ne_zero_of_pair hab)) := by
  have ha := hab.ne_zero 0
  have hb := hab.ne_zero 1
  have hab0 := add_ne_zero_of_pair hab
  set v := (f (mk K b hb)).rep
  set u := (f (mk K (a + b) hab0)).rep
  have hv : v ≠ 0 := rep_ne_zero _
  have hu : u ≠ 0 := rep_ne_zero _
  have hmem : u ∈ Submodule.span L {a', v} :=
    (mem_span_pair_iff_of_preservesLines hf hfa (mk_rep _) (mk_rep _)).2
      (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩)
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hmem
  have hinj := injective_mk_pair_add hab
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hst
    have hmk : f (mk K (a + b) hab0) = f (mk K b hb) := by
      rw [← mk_rep (f (mk K (a + b) hab0)), ← mk_rep (f (mk K b hb))]
      exact (mk_eq_mk_iff' L u v hu hv).2 ⟨t, hst⟩
    have hfin : (2 : Fin 3) = 1 := hinj (by simpa using hf.injective hmk)
    exact absurd hfin (by decide)
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hst
    have hmk : f (mk K (a + b) hab0) = f (mk K a ha) := by
      rw [← mk_rep (f (mk K (a + b) hab0)), ← hfa]
      exact (mk_eq_mk_iff' L u a' hu ha').2 ⟨s, hst⟩
    have hfin : (2 : Fin 3) = 0 := hinj (by simpa using hf.injective hmk)
    exact absurd hfin (by decide)
  have hsum : a' + (s⁻¹ * t) • v = s⁻¹ • u := by
    rw [← hst, smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul, smul_smul]
  refine ⟨(s⁻¹ * t) • v, smul_ne_zero (mul_ne_zero (inv_ne_zero hs) ht) hv,
    hsum ▸ smul_ne_zero (inv_ne_zero hs) hu, ?_, ?_⟩
  · rw [← mk_rep (f (mk K b hb))]
    exact (mk_eq_mk_iff' L _ _ _ hv).2 ⟨s⁻¹ * t, rfl⟩
  · rw [← mk_rep (f (mk K (a + b) hab0))]
    exact (mk_eq_mk_iff' L _ _ _ hu).2 ⟨s⁻¹, hsum.symm⟩

/-! ### Lifting representatives off the base line `K ∙ e` -/

private noncomputable def rawMap {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    (x : V) : W :=
  open Classical in
  if hx : x ∉ K ∙ e then
    (exists_add_of_preservesLines hf (linearIndependent_pair_of_not_mem_span he hx) he' hfe).choose
  else 0

private lemma rawMap_spec {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x : V} (hx : x ∉ K ∙ e) :
    ∃ (hx' : rawMap hf he he' hfe x ≠ 0) (hex' : e' + rawMap hf he he' hfe x ≠ 0),
      mk L (rawMap hf he he' hfe x) hx' = f (mk K x (ne_zero_of_not_mem_span hx)) ∧
      mk L (e' + rawMap hf he he' hfe x) hex' =
        f (mk K (e + x) (add_ne_zero_of_pair (linearIndependent_pair_of_not_mem_span he hx))) := by
  classical
  have hspec := (exists_add_of_preservesLines hf
    (linearIndependent_pair_of_not_mem_span he hx) he' hfe).choose_spec
  have hdef : rawMap hf he he' hfe x =
      (exists_add_of_preservesLines hf
        (linearIndependent_pair_of_not_mem_span he hx) he' hfe).choose := by
    simp only [rawMap, hx, not_false_eq_true, ↓reduceDIte]
  obtain ⟨hx', hex', h1, h2⟩ := hspec
  exact ⟨hdef ▸ hx', hdef ▸ hex',
    by convert h1 using 1; exact mk_eq_mk_of_eq hdef,
    by convert h2 using 1; exact mk_eq_mk_of_eq (congrArg (e' + ·) hdef)⟩

private lemma rawMap_ne_zero {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x : V} (hx : x ∉ K ∙ e) : rawMap hf he he' hfe x ≠ 0 :=
  (rawMap_spec hf he he' hfe hx).1

private lemma mk_rawMap {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x : V} (hx : x ∉ K ∙ e) (hx0 : x ≠ 0 := ne_zero_of_not_mem_span hx) :
    mk L (rawMap hf he he' hfe x) (rawMap_ne_zero hf he he' hfe hx) = f (mk K x hx0) :=
  (rawMap_spec hf he he' hfe hx).2.2.1

private lemma add_rawMap_ne_zero {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x : V} (hx : x ∉ K ∙ e) : e' + rawMap hf he he' hfe x ≠ 0 :=
  (rawMap_spec hf he he' hfe hx).2.1

private lemma mk_add_rawMap {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x : V} (hx : x ∉ K ∙ e)
    (hex0 : e + x ≠ 0 := add_ne_zero_of_pair (linearIndependent_pair_of_not_mem_span he hx)) :
    mk L (e' + rawMap hf he he' hfe x) (add_rawMap_ne_zero hf he he' hfe hx) =
      f (mk K (e + x) hex0) :=
  (rawMap_spec hf he he' hfe hx).2.2.2

private lemma rawMap_add_of_linearIndependent {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x y : V} (h : LinearIndependent K ![e, x, y]) :
    rawMap hf he he' hfe (x + y) = rawMap hf he he' hfe x + rawMap hf he he' hfe y := by
  let g := rawMap hf he he' hfe
  have hx : x ∉ K ∙ e := not_mem_span_pair_left h
  have hy : y ∉ K ∙ e := not_mem_span_pair_right h
  have hxy : x + y ∉ K ∙ e := fun hxy ↦ by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hxy
    have h0 := (eq_of_triple h (a := a) (b := -1) (c := -1) (a' := 0) (b' := 0) (c' := 0)
      (by rw [ha]; simp [add_assoc])).2.1
    norm_num at h0
  have htri : LinearIndependent L ![e', g x, g y] :=
    linearIndependent_triple_of_preservesLines hf h hfe (mk_rawMap hf he he' hfe hx)
      (mk_rawMap hf he he' hfe hy)
  obtain ⟨γ, δ, hγδ⟩ := Submodule.mem_span_pair.1 <|
    (mem_span_pair_iff_of_preservesLines hf (mk_rawMap hf he he' hfe hx)
      (mk_rawMap hf he he' hfe hy) (mk_rawMap hf he he' hfe hxy)).2
      (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩)
  have coeff_one {u v : V} (hu : u ∉ K ∙ e) (hv : v ∉ K ∙ e) (huv : u + v ∉ K ∙ e)
      (hli : LinearIndependent L ![e', g u, g v]) {c d : L}
      (hcd : c • g u + d • g v = g (u + v)) : c = 1 := by
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 <|
      (mem_span_pair_iff_of_preservesLines hf (mk_add_rawMap hf he he' hfe hu)
        (mk_rawMap hf he he' hfe hv) (mk_add_rawMap hf he he' hfe huv)).2
        (Submodule.mem_span_pair.2 ⟨1, 1, by simp [add_assoc]⟩)
    have heq : α • e' + α • g u + β • g v = (1 : L) • e' + c • g u + d • g v := by
      simpa only [smul_add, one_smul, add_assoc, hcd] using hαβ
    obtain ⟨hα, hcα, -⟩ := eq_of_triple hli heq
    exact hcα.symm.trans hα
  have hγ : γ = 1 := coeff_one hx hy hxy htri hγδ
  have htri' : LinearIndependent L ![e', g y, g x] := by
    have hcomp : (![e', g x, g y] ∘ (![0, 2, 1] : Fin 3 → Fin 3)) = ![e', g y, g x] := by
      ext i; fin_cases i <;> rfl
    rw [← hcomp]
    exact htri.comp ![0, 2, 1] (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  have hδ : δ = 1 := coeff_one hy hx (by rwa [add_comm]) htri'
    (by rw [add_comm, hγδ, add_comm])
  rw [← hγδ, hγ, hδ, one_smul, one_smul]

private lemma rawMap_add_of_not_mem_span {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x y : V} (hx : x ∉ K ∙ e) (hy : y ∉ K ∙ e) (hxy : x + y ∉ K ∙ e) :
    rawMap hf he he' hfe (x + y) = rawMap hf he he' hfe x + rawMap hf he he' hfe y := by
  by_cases h : LinearIndependent K ![e, x, y]
  · exact rawMap_add_of_linearIndependent hf he he' hfe h
  have hymem : y ∈ Submodule.span K {e, x} :=
    mem_span_of_not_linearIndependent_triple he hx hy h
  obtain ⟨z, hxz⟩ := exists_linearIndependent_triple_of_pair hV
    (linearIndependent_pair_of_not_mem_span he hx)
  have hyz : LinearIndependent K ![e, y, z] :=
    linearIndependent_triple_of_mem_span_not_mem hxz hymem hy
  have hxyz : LinearIndependent K ![e, x + y, z] :=
    linearIndependent_triple_of_mem_span_not_mem hxz
      (add_mem (Submodule.subset_span (by simp)) hymem) hxy
  have hxyz' : LinearIndependent K ![e, x, y + z] := by
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.1 hymem
    refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_add] at hg
    have hlin : (g 0 + g 2 * r) • e + (g 1 + g 2 * s) • x + g 2 • z =
        (0 : K) • e + (0 : K) • x + (0 : K) • z := by
      simp only [add_smul, mul_smul, zero_smul, add_zero]
      rw [← hg]; abel
    obtain ⟨h0, h1, h2⟩ := eq_of_triple hxz hlin
    have hg1 : g 1 = 0 := by simpa [h2] using h1
    have hg0 : g 0 = 0 := by simpa [h2] using h0
    intro i; fin_cases i <;> assumption
  have h1 := rawMap_add_of_linearIndependent hf he he' hfe hyz
  have h2 := rawMap_add_of_linearIndependent hf he he' hfe hxyz
  have h3 := rawMap_add_of_linearIndependent hf he he' hfe hxyz'
  rw [add_assoc] at h2
  exact add_right_cancel (by rw [← h2, h3, h1, add_assoc])

private lemma rawMap_add_sub_eq_of_linearIndependent {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {a z₁ z₂ : V} (ha : a ∈ K ∙ e) (hz : LinearIndependent K ![e, z₁, z₂]) :
    rawMap hf he he' hfe (a + z₁) - rawMap hf he he' hfe z₁ =
      rawMap hf he he' hfe (a + z₂) - rawMap hf he he' hfe z₂ := by
  have hz₁ : z₁ ∉ K ∙ e := not_mem_span_pair_left hz
  have hz₂ : z₂ ∉ K ∙ e := not_mem_span_pair_right hz
  have hd : z₂ - z₁ ∉ K ∙ e := fun h ↦
    not_mem_span_of_linearIndependent_triple hz <| by
      have h1 : z₂ - z₁ ∈ Submodule.span K {e, z₁} :=
        Submodule.span_mono (by simp) h
      have h2 := add_mem h1 (Submodule.subset_span (by simp : z₁ ∈ ({e, z₁} : Set V)))
      simpa [sub_add_cancel] using h2
  have haz₁ : a + z₁ ∉ K ∙ e := fun h ↦ hz₁ (by simpa using sub_mem h ha)
  have haz₂ : a + z₂ ∉ K ∙ e := fun h ↦ hz₂ (by simpa using sub_mem h ha)
  have h1 := rawMap_add_of_not_mem_span hf hV he he' hfe haz₁ hd
    (by simpa [add_assoc, add_sub_cancel] using haz₂)
  have h2 := rawMap_add_of_not_mem_span hf hV he he' hfe hz₁ hd
    (by simpa [add_sub_cancel] using hz₂)
  rw [add_assoc, add_sub_cancel] at h1
  rw [add_sub_cancel] at h2
  rw [h1, h2]
  abel

private lemma rawMap_add_sub_eq {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {a z₁ z₂ : V} (ha : a ∈ K ∙ e) (hz₁ : z₁ ∉ K ∙ e) (hz₂ : z₂ ∉ K ∙ e) :
    rawMap hf he he' hfe (a + z₁) - rawMap hf he he' hfe z₁ =
      rawMap hf he he' hfe (a + z₂) - rawMap hf he he' hfe z₂ := by
  by_cases h : LinearIndependent K ![e, z₁, z₂]
  · exact rawMap_add_sub_eq_of_linearIndependent hf hV he he' hfe ha h
  have hz₂mem : z₂ ∈ Submodule.span K {e, z₁} :=
    mem_span_of_not_linearIndependent_triple he hz₁ hz₂ h
  obtain ⟨z₃, hz₁₃⟩ := exists_linearIndependent_triple_of_pair hV
    (linearIndependent_pair_of_not_mem_span he hz₁)
  have hz₂₃ : LinearIndependent K ![e, z₂, z₃] :=
    linearIndependent_triple_of_mem_span_not_mem hz₁₃ hz₂mem hz₂
  exact (rawMap_add_sub_eq_of_linearIndependent hf hV he he' hfe ha hz₁₃).trans
    (rawMap_add_sub_eq_of_linearIndependent hf hV he he' hfe ha hz₂₃).symm

/-! ### Extension to all of `V` and additivity -/

private noncomputable def fullMap {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    (x : V) : W :=
  open Classical in
  let z₀ := (exists_not_mem_span_of_rank_ge_three hV e).choose
  if x ∈ K ∙ e then rawMap hf he he' hfe (x + z₀) - rawMap hf he he' hfe z₀
  else rawMap hf he he' hfe x

private lemma fullMap_of_not_mem {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x : V} (hx : x ∉ K ∙ e) :
    fullMap hf hV he he' hfe x = rawMap hf he he' hfe x := by
  classical
  simp [fullMap, hx]

private lemma fullMap_of_mem {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {a z : V} (ha : a ∈ K ∙ e) (hz : z ∉ K ∙ e) :
    fullMap hf hV he he' hfe a = rawMap hf he he' hfe (a + z) - rawMap hf he he' hfe z := by
  classical
  simp only [fullMap, ha, ↓reduceIte]
  exact rawMap_add_sub_eq hf hV he he' hfe ha
    (exists_not_mem_span_of_rank_ge_three hV e).choose_spec hz

private lemma fullMap_zero {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he)) :
    fullMap hf hV he he' hfe 0 = 0 := by
  obtain ⟨z, hz⟩ := exists_not_mem_span_of_rank_ge_three hV e
  rw [fullMap_of_mem hf hV he he' hfe (zero_mem _) hz, zero_add, sub_self]

private lemma fullMap_mem_eq_smul {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {a z : V} (ha : a ∈ K ∙ e) (hz : z ∉ K ∙ e) :
    ∃ α : L, fullMap hf hV he he' hfe a = α • e' ∧
      rawMap hf he he' hfe (a + z) = α • e' + rawMap hf he he' hfe z := by
  obtain ⟨u, hzu⟩ := exists_linearIndependent_triple_of_pair hV
    (linearIndependent_pair_of_not_mem_span he hz)
  have hu : u ∉ K ∙ e := not_mem_span_pair_right hzu
  have haz : a + z ∉ K ∙ e := fun h ↦ hz (by simpa using sub_mem h ha)
  have hau : a + u ∉ K ∙ e := fun h ↦ hu (by simpa using sub_mem h ha)
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 <|
    (mem_span_pair_iff_of_preservesLines hf hfe
      (mk_rawMap hf he he' hfe hz (ne_zero_of_not_mem_span hz))
      (mk_rawMap hf he he' hfe haz (ne_zero_of_not_mem_span haz))).2
      (add_mem (Submodule.span_mono (by simp) ha) (Submodule.subset_span (by simp)))
  obtain ⟨γ, δ, hγδ⟩ := Submodule.mem_span_pair.1 <|
    (mem_span_pair_iff_of_preservesLines hf hfe
      (mk_rawMap hf he he' hfe hu (ne_zero_of_not_mem_span hu))
      (mk_rawMap hf he he' hfe hau (ne_zero_of_not_mem_span hau))).2
      (add_mem (Submodule.span_mono (by simp) ha) (Submodule.subset_span (by simp)))
  have hsub := rawMap_add_sub_eq hf hV he he' hfe ha hz hu
  have heq : α • e' + (β - 1) • rawMap hf he he' hfe z + (0 : L) • rawMap hf he he' hfe u =
      γ • e' + (0 : L) • rawMap hf he he' hfe z + (δ - 1) • rawMap hf he he' hfe u := by
    rw [← hαβ, ← hγδ] at hsub
    simp only [sub_smul, one_smul, zero_smul, add_zero]
    calc α • e' + (β • rawMap hf he he' hfe z - rawMap hf he he' hfe z)
        = α • e' + β • rawMap hf he he' hfe z - rawMap hf he he' hfe z := by abel
      _ = γ • e' + δ • rawMap hf he he' hfe u - rawMap hf he he' hfe u := hsub
      _ = γ • e' + (δ • rawMap hf he he' hfe u - rawMap hf he he' hfe u) := by abel
  have htri : LinearIndependent L ![e', rawMap hf he he' hfe z, rawMap hf he he' hfe u] :=
    linearIndependent_triple_of_preservesLines hf hzu hfe
      (mk_rawMap hf he he' hfe hz (ne_zero_of_not_mem_span hz))
      (mk_rawMap hf he he' hfe hu (ne_zero_of_not_mem_span hu))
  have hβ : β = 1 := sub_eq_zero.1 (eq_of_triple htri heq).2.1
  have hraw : rawMap hf he he' hfe (a + z) = α • e' + rawMap hf he he' hfe z := by
    rw [← hαβ, hβ, one_smul]
  refine ⟨α, ?_, hraw⟩
  rw [fullMap_of_mem hf hV he he' hfe ha hz, hraw, add_sub_cancel_right]

private lemma fullMap_mem_spec {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {a : V} (ha : a ∈ K ∙ e) (ha0 : a ≠ 0) :
    ∃ hfa0 : fullMap hf hV he he' hfe a ≠ 0,
      mk L (fullMap hf hV he he' hfe a) hfa0 = f (mk K a ha0) := by
  obtain ⟨z, hz⟩ := exists_not_mem_span_of_rank_ge_three hV e
  have haz : a + z ∉ K ∙ e := fun h ↦ hz (by simpa using sub_mem h ha)
  obtain ⟨α, hfa, hraw⟩ := fullMap_mem_eq_smul hf hV he he' hfe ha hz
  have hα : α ≠ 0 := by
    rintro rfl
    have heq' : rawMap hf he he' hfe (a + z) = rawMap hf he he' hfe z := by
      simpa using hraw
    have hmk : f (mk K (a + z) (ne_zero_of_not_mem_span haz)) =
        f (mk K z (ne_zero_of_not_mem_span hz)) := by
      rw [← mk_rawMap hf he he' hfe haz (ne_zero_of_not_mem_span haz),
        ← mk_rawMap hf he he' hfe hz (ne_zero_of_not_mem_span hz)]
      exact mk_eq_mk_of_eq heq'
    obtain ⟨k, hk⟩ := (mk_eq_mk_iff' K _ _ _ _).1 (hf.injective hmk)
    have ha_eq : a = (k - 1) • z := by rw [sub_smul, one_smul, hk]; abel
    have hk1 : k - 1 ≠ 0 := fun h ↦ ha0 (by rw [ha_eq, h, zero_smul])
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    exact hz (Submodule.mem_span_singleton.2
      ⟨(k - 1)⁻¹ * r, by rw [mul_smul, inv_smul_eq_iff₀ hk1, ha_eq]⟩)
  refine ⟨by rw [hfa]; exact smul_ne_zero hα he', ?_⟩
  have hmk_ae : mk K a ha0 = mk K e he := (mk_eq_mk_iff_mem_span ha0 he).2 ha
  rw [hmk_ae, ← hfe]
  exact (mk_eq_mk_iff' L _ _ _ he').2 ⟨α, hfa.symm⟩

private lemma fullMap_ne_zero {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {v : V} (hv : v ≠ 0) : fullMap hf hV he he' hfe v ≠ 0 := by
  by_cases hvmem : v ∈ K ∙ e
  · exact (fullMap_mem_spec hf hV he he' hfe hvmem hv).1
  · rw [fullMap_of_not_mem hf hV he he' hfe hvmem]
    exact rawMap_ne_zero hf he he' hfe hvmem

private lemma mk_fullMap {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {v : V} (hv : v ≠ 0) :
    mk L (fullMap hf hV he he' hfe v) (fullMap_ne_zero hf hV he he' hfe hv) = f (mk K v hv) := by
  by_cases hvmem : v ∈ K ∙ e
  · exact (fullMap_mem_spec hf hV he he' hfe hvmem hv).2
  · simp_rw [fullMap_of_not_mem hf hV he he' hfe hvmem]
    exact mk_rawMap hf he he' hfe hvmem hv

private lemma fullMap_add {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    (x y : V) :
    fullMap hf hV he he' hfe (x + y) =
      fullMap hf hV he he' hfe x + fullMap hf hV he he' hfe y := by
  by_cases hx : x ∈ K ∙ e <;> by_cases hy : y ∈ K ∙ e
  · obtain ⟨z, hz⟩ := exists_not_mem_span_of_rank_ge_three hV e
    have hyz : y + z ∉ K ∙ e := fun h ↦ hz (by simpa using sub_mem h hy)
    rw [fullMap_of_mem hf hV he he' hfe (add_mem hx hy) hz,
      fullMap_of_mem hf hV he he' hfe hx hyz,
      fullMap_of_mem hf hV he he' hfe hy hz, add_assoc]
    abel
  · have hxy : x + y ∉ K ∙ e := fun h ↦ hy (by simpa using sub_mem h hx)
    rw [fullMap_of_not_mem hf hV he he' hfe hxy, fullMap_of_not_mem hf hV he he' hfe hy,
      fullMap_of_mem hf hV he he' hfe hx hy, sub_add_cancel]
  · have hxy : x + y ∉ K ∙ e := fun h ↦ hx (by simpa using sub_mem h hy)
    rw [fullMap_of_not_mem hf hV he he' hfe hxy, fullMap_of_not_mem hf hV he he' hfe hx,
      fullMap_of_mem hf hV he he' hfe hy hx, add_comm y x]
    abel
  · by_cases hxy : x + y ∈ K ∙ e
    · obtain ⟨z, hxz⟩ := exists_linearIndependent_triple_of_pair hV
        (linearIndependent_pair_of_not_mem_span he hx)
      have hz : z ∉ K ∙ e := not_mem_span_pair_right hxz
      have hyz : y + z ∉ K ∙ e := fun h ↦
        not_mem_span_of_linearIndependent_triple hxz <| by
          have h1 : z - x ∈ K ∙ e := by
            have := sub_mem h hxy
            rwa [show y + z - (x + y) = z - x by abel] at this
          have h2 : z - x ∈ Submodule.span K {e, x} := Submodule.span_mono (by simp) h1
          have h3 := add_mem h2 (Submodule.subset_span (by simp : x ∈ ({e, x} : Set V)))
          simpa [sub_add_cancel] using h3
      have hxyz : x + (y + z) ∉ K ∙ e := fun h ↦ hz (by
        rw [← add_assoc] at h; simpa using sub_mem h hxy)
      rw [fullMap_of_mem hf hV he he' hfe hxy hz, fullMap_of_not_mem hf hV he he' hfe hx,
        fullMap_of_not_mem hf hV he he' hfe hy, add_assoc,
        rawMap_add_of_not_mem_span hf hV he he' hfe hx hyz hxyz,
        rawMap_add_of_not_mem_span hf hV he he' hfe hy hz hyz]
      abel
    · rw [fullMap_of_not_mem hf hV he he' hfe hxy, fullMap_of_not_mem hf hV he he' hfe hx,
        fullMap_of_not_mem hf hV he he' hfe hy]
      exact rawMap_add_of_not_mem_span hf hV he he' hfe hx hy hxy

/-! ### Semilinearity and surjectivity helpers -/

private lemma exists_smul_eq_of_preservesLines {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    (k : K) (v : V) :
    ∃ c : L, fullMap hf hV he he' hfe (k • v) = c • fullMap hf hV he he' hfe v := by
  by_cases hk : k = 0
  · exact ⟨0, by simp [hk, fullMap_zero]⟩
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv, fullMap_zero]⟩
  have hkv : k • v ≠ 0 := smul_ne_zero hk hv
  have hmk : mk L (fullMap hf hV he he' hfe (k • v)) (fullMap_ne_zero hf hV he he' hfe hkv) =
      mk L (fullMap hf hV he he' hfe v) (fullMap_ne_zero hf hV he he' hfe hv) := by
    rw [mk_fullMap hf hV he he' hfe hkv, mk_fullMap hf hV he he' hfe hv]
    congr 1
    exact (mk_eq_mk_iff' K _ _ hkv hv).2 ⟨k, rfl⟩
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' L _ _ _ _).1 hmk
  exact ⟨c, hc.symm⟩

private lemma fullMap_smul_eq_of_pair {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {k : K} {u v : V} {c : L} (huv : LinearIndependent K ![u, v])
    (hu : fullMap hf hV he he' hfe (k • u) = c • fullMap hf hV he he' hfe u) :
    fullMap hf hV he he' hfe (k • v) = c • fullMap hf hV he he' hfe v := by
  let g := fullMap hf hV he he' hfe
  obtain ⟨b, hb⟩ := exists_smul_eq_of_preservesLines hf hV he he' hfe k v
  obtain ⟨d, hd⟩ := exists_smul_eq_of_preservesLines hf hV he he' hfe k (u + v)
  have hli : LinearIndependent L ![g u, g v] :=
    linearIndependent_pair_of_preservesLines hf huv
      (mk_fullMap hf hV he he' hfe (huv.ne_zero 0))
      (mk_fullMap hf hV he he' hfe (huv.ne_zero 1))
  have heq : c • g u + b • g v = d • g u + d • g v := by
    rw [← hu, ← hb, ← fullMap_add, ← smul_add]
    simpa only [g, fullMap_add, smul_add] using hd
  obtain ⟨hcd, hbd⟩ := hli.eq_of_pair heq
  rw [hb, hbd, ← hcd]

private lemma fullMap_smul_all {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {k : K} {c : L} (hc : fullMap hf hV he he' hfe (k • e) = c • fullMap hf hV he he' hfe e)
    (v : V) : fullMap hf hV he he' hfe (k • v) = c • fullMap hf hV he he' hfe v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [fullMap_zero]
  by_cases hvmem : v ∈ K ∙ e
  · have h1 : (1 : Cardinal) < Module.rank K V :=
      lt_of_lt_of_le (by norm_cast : (1 : Cardinal) < (3 : ℕ)) hV
    obtain ⟨u, heu⟩ := exists_linearIndependent_pair_of_one_lt_rank h1 he
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hvmem
    have ha : a ≠ 0 := fun h ↦ hv (by rw [h, zero_smul])
    have hgu := fullMap_smul_eq_of_pair hf hV he he' hfe heu hc
    have huv : LinearIndependent K ![u, a • e] := by
      simpa using (LinearIndependent.pair_smul_smul_iff isUnit_one ha.isUnit).2
        (LinearIndependent.pair_symm_iff.1 heu)
    exact fullMap_smul_eq_of_pair hf hV he he' hfe huv hgu
  · exact fullMap_smul_eq_of_pair hf hV he he' hfe
      (linearIndependent_pair_of_not_mem_span he hvmem) hc

private lemma surjective_ringHom_of_map_eq {f : ℙ K V → ℙ L W}
    (hf : PreservesLines f) (hV : 1 < Module.rank K V) (hsurj : Function.Surjective f)
    {σ : K →+* L} {S : V →ₛₗ[σ] W} (hS : Function.Injective S) (hmap : map S hS = f) :
    Function.Surjective σ := by
  have hV_nt : Nontrivial V := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hV)
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  obtain ⟨v, huv⟩ := exists_linearIndependent_pair_of_one_lt_rank hV hu
  have hS_mk : ∀ {x : V} (hx : x ≠ 0),
      mk L (S x) (map_zero S ▸ hS.ne hx) = f (mk K x hx) := fun hx ↦ by
    rw [← hmap, map_mk]
  have hli : LinearIndependent L ![S u, S v] :=
    linearIndependent_pair_of_preservesLines hf huv (hS_mk (huv.ne_zero 0)) (hS_mk (huv.ne_zero 1))
  intro b
  have hne : S u + b • S v ≠ 0 := fun h0 ↦
    one_ne_zero (hli.eq_of_pair (s := 1) (t := b) (s' := 0) (t' := 0) (by simpa using h0)).1
  obtain ⟨x, hx⟩ := hsurj (mk L (S u + b • S v) hne)
  have hwx : mk L (S x.rep) (map_zero S ▸ hS.ne x.rep_ne_zero) = mk L (S u + b • S v) hne := by
    rw [hS_mk x.rep_ne_zero, mk_rep, hx]
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' L _ _ _ _).1 hwx
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact (map_zero S ▸ hS.ne x.rep_ne_zero) hc.symm
  have hw_mem : x.rep ∈ Submodule.span K {u, v} :=
    (mem_span_pair_iff_of_preservesLines hf (hS_mk (huv.ne_zero 0)) (hS_mk (huv.ne_zero 1))
      (hS_mk x.rep_ne_zero)).1
      (Submodule.mem_span_pair.2 ⟨c, c * b, by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← smul_smul, ← smul_add, hc]⟩)
  obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.1 hw_mem
  have heq : σ r • S u + σ s • S v = c • S u + (c * b) • S v := by
    rw [← map_smulₛₗ, ← map_smulₛₗ, ← map_add, hrs, ← hc, smul_add, smul_smul]
  obtain ⟨hr, hs⟩ := hli.eq_of_pair heq
  refine ⟨r⁻¹ * s, ?_⟩
  rw [map_mul, map_inv₀, hr, hs, inv_mul_cancel_left₀ hc0]

private lemma surjective_semilinear_of_surjective_ringHom {f : ℙ K V → ℙ L W}
    (hsurj : Function.Surjective f) {σ : K →+* L} (hσ : Function.Surjective σ)
    {S : V →ₛₗ[σ] W} (hS : Function.Injective S) (hmap : map S hS = f) :
    Function.Surjective S := fun w ↦ by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, map_zero S⟩
  obtain ⟨x, hx⟩ := hsurj (mk L w hw)
  have hwx : mk L (S x.rep) (map_zero S ▸ hS.ne x.rep_ne_zero) = mk L w hw := by
    rw [← map_mk S hS x.rep x.rep_ne_zero, hmap, mk_rep, hx]
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' L _ _ _ _).1 hwx
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact (map_zero S ▸ hS.ne x.rep_ne_zero) hc.symm
  obtain ⟨a, ha⟩ := hσ c⁻¹
  exact ⟨a • x.rep, by rw [map_smulₛₗ, ha, ← hc, inv_smul_smul₀ hc0]⟩

end Helpers

/-! ### Main theorems -/

section Main

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- **Fundamental theorem of projective geometry (injective form).** Every line-preserving map
between projective spaces over division rings, with source of rank at least three, is induced by
an injective semilinear map over a ring homomorphism `σ : K →+* L`. -/
theorem exists_semilinear_of_preservesLines (hV : 3 ≤ Module.rank K V)
    {f : ℙ K V → ℙ L W} (hf : PreservesLines f) :
    ∃ (σ : K →+* L) (S : V →ₛₗ[σ] W) (hS : Function.Injective S), map S hS = f := by
  have : Nontrivial V :=
    rank_pos_iff_nontrivial.1 (lt_of_lt_of_le (by norm_cast : (0 : Cardinal) < (3 : ℕ)) hV)
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  let e' := (f (mk K e he)).rep
  have he' : e' ≠ 0 := rep_ne_zero _
  have hfe : mk L e' he' = f (mk K e he) := mk_rep _
  let g := fullMap hf hV he he' hfe
  have hg_add : ∀ x y, g (x + y) = g x + g y := fullMap_add hf hV he he' hfe
  have hge0 : g e ≠ 0 := fullMap_ne_zero hf hV he he' hfe he
  have hσ_exists : ∀ k : K, ∃ c : L, g (k • e) = c • g e := fun k ↦
    exists_smul_eq_of_preservesLines hf hV he he' hfe k e
  let σ_fun : K → L := fun k ↦ (hσ_exists k).choose
  have hσ_spec : ∀ k : K, g (k • e) = σ_fun k • g e := fun k ↦ (hσ_exists k).choose_spec
  have hσ_all : ∀ (k : K) (v : V), g (k • v) = σ_fun k • g v := fun k ↦
    fullMap_smul_all hf hV he he' hfe (hσ_spec k)
  let σ : K →+* L :=
    { toFun := σ_fun
      map_one' := smul_left_injective L hge0 (by dsimp only; rw [← hσ_spec 1, one_smul, one_smul])
      map_mul' := fun a b ↦ smul_left_injective L hge0 (by
        dsimp only; rw [← hσ_spec (a * b), mul_smul, hσ_all a (b • e), hσ_spec b, mul_smul])
      map_zero' := smul_left_injective L hge0 (by
        dsimp only; rw [← hσ_spec 0, zero_smul, zero_smul]; exact fullMap_zero hf hV he he' hfe)
      map_add' := fun a b ↦ smul_left_injective L hge0 (by
        dsimp only; rw [← hσ_spec (a + b), add_smul, hg_add, hσ_spec a, hσ_spec b, add_smul]) }
  let S : V →ₛₗ[σ] W :=
    { toFun := g
      map_add' := hg_add
      map_smul' := hσ_all }
  have hS : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    exact fullMap_ne_zero hf hV he he' hfe hv0 hv
  refine ⟨σ, S, hS, funext fun x ↦ ?_⟩
  induction x using Projectivization.ind with | h v hv =>
  rw [map_mk]
  exact mk_fullMap hf hV he he' hfe hv

/-- **Fundamental theorem of projective geometry (bijective form).** Every line-preserving
surjection (hence bijection) between projective spaces over division rings, with source of rank
at least three, is induced by a bijective semilinear map over a ring equivalence `σ : K ≃+* L`. -/
theorem exists_ringEquiv_of_preservesLines (hV : 3 ≤ Module.rank K V)
    {f : ℙ K V → ℙ L W} (hf : PreservesLines f) (hsurj : Function.Surjective f) :
    ∃ (σ : K ≃+* L) (S : V →ₛₗ[(σ : K →+* L)] W) (hS : Function.Bijective S), map S hS.1 = f := by
  have h1 : (1 : Cardinal) < Module.rank K V :=
    lt_of_lt_of_le (by norm_cast : (1 : Cardinal) < (3 : ℕ)) hV
  obtain ⟨σ, S, hS_inj, hmap⟩ := exists_semilinear_of_preservesLines hV hf
  have hσ_surj := surjective_ringHom_of_map_eq hf h1 hsurj hS_inj hmap
  have hS_surj := surjective_semilinear_of_surjective_ringHom hsurj hσ_surj hS_inj hmap
  let σe : K ≃+* L := RingEquiv.ofBijective σ ⟨σ.injective, hσ_surj⟩
  exact ⟨σe, S, ⟨hS_inj, hS_surj⟩, hmap⟩

/-- **Cross-space fundamental theorem of projective geometry over a field.** When the target
scalars form a field `L` and the source has rank at least three, every line-preserving surjection
`f : ℙ K V → ℙ L W` is induced by a bijective semilinear map over a unique ring equivalence
`σ : K ≃+* L`. -/
theorem existsUnique_ringEquiv_of_preservesLines {L : Type*} [Field L] [Module L W]
    (hV : 3 ≤ Module.rank K V) {f : ℙ K V → ℙ L W}
    (hf : PreservesLines f) (hsurj : Function.Surjective f) :
    ∃! σ : K ≃+* L, ∃ (S : V →ₛₗ[(σ : K →+* L)] W) (hS : Function.Bijective S),
      map S hS.1 = f := by
  have h1 : (1 : Cardinal) < Module.rank K V :=
    lt_of_lt_of_le (by norm_cast : (1 : Cardinal) < (3 : ℕ)) hV
  obtain ⟨σ, S, hS, hmap⟩ := exists_ringEquiv_of_preservesLines hV hf hsurj
  refine ⟨σ, ⟨S, hS, hmap⟩, ?_⟩
  rintro σ' ⟨S', hS', hmap'⟩
  have : RingHomSurjective (σ : K →+* L) := ⟨σ.surjective⟩
  have hhom : (σ : K →+* L) = (σ' : K →+* L) :=
    ringHom_eq_of_map_eq_map h1 hS.1 hS'.1 (hmap.trans hmap'.symm)
  exact (RingEquiv.ext fun x ↦ RingHom.congr_fun hhom x).symm

/-- Over a division ring with a unique ring endomorphism (in particular over `ℝ`, by
`Real.RingHom.unique`), every line-preserving surjection between projective spaces of source rank
at least three is induced by a linear equivalence. -/
theorem exists_linearEquiv_of_preservesLines {W : Type*} [AddCommGroup W] [Module K W]
    [Subsingleton (K →+* K)] (hV : 3 ≤ Module.rank K V) {f : ℙ K V → ℙ K W}
    (hf : PreservesLines f) (hsurj : Function.Surjective f) :
    ∃ S : V ≃ₗ[K] W, map (S : V →ₗ[K] W) S.injective = f := by
  obtain ⟨σ, S, hS, hmap⟩ := exists_ringEquiv_of_preservesLines hV hf hsurj
  have hσ : (σ : K →+* K) = RingHom.id K := Subsingleton.elim _ _
  let S_lin : V →ₗ[K] W :=
    { toFun := S
      map_add' := S.map_add'
      map_smul' := fun k v ↦ by simp [hσ] }
  exact ⟨LinearEquiv.ofBijective S_lin hS, hmap⟩

end Main

end Projectivization
