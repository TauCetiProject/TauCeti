/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Collineation

import TauCeti.LinearAlgebra.Dimension.ProperSubspace
import TauCeti.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Companion
import TauCeti.LinearAlgebra.LinearIndependent.Triple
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
automorphism (in particular for `K = ℝ`, by `Real.ringHom_apply`), `f` is induced by a linear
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

/-! ### Lifting representatives off the base line `K ∙ e` -/

section Helpers

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

private lemma linearIndependent_pair_of_not_mem_span {e x : V} (he : e ≠ 0) (hx : x ∉ K ∙ e) :
    LinearIndependent K ![e, x] :=
  (LinearIndependent.pair_iff' he).2 fun a ha ↦ hx (ha ▸ Submodule.mem_span_singleton.2 ⟨a, rfl⟩)

private lemma exists_not_mem_span_of_rank_ge_three (hV : 3 ≤ Module.rank K V) (e : V) :
    ∃ z : V, z ∉ K ∙ e := by
  have h1 : (1 : Cardinal) < Module.rank K V :=
    lt_of_lt_of_le (by norm_cast : (1 : Cardinal) < (3 : ℕ)) hV
  simpa using Submodule.exists_notMem_span_finset_of_card_lt_rank (s := {e}) (by simpa using h1)

private lemma exists_triple_of_pair (hV : 3 ≤ Module.rank K V)
    {e x : V} (hex : LinearIndependent K ![e, x]) : ∃ z : V, LinearIndependent K ![e, x, z] := by
  have h2 : ((2 : ℕ) : Cardinal) < Module.rank K V :=
    lt_of_lt_of_le (by norm_cast : ((2 : ℕ) : Cardinal) < (3 : ℕ)) hV
  obtain ⟨z, hz⟩ := exists_linearIndependent_snoc_of_lt_rank hex h2
  exact ⟨z, by simpa using hz⟩

private lemma sub_not_mem_span_of_triple {e x z : V} (h : LinearIndependent K ![e, x, z]) :
    z - x ∉ K ∙ e := by
  simpa [sub_eq_neg_add] using
    (h.pair_smul_add_smul (a := -1) (b := 1) (.inr one_ne_zero)).notMem_span_image
      (s := {0}) (x := 1) (by decide)

private noncomputable def rawMap {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    (x : V) : W :=
  open Classical in
  if hx : x ∉ K ∙ e then
    (hf.exists_mk_eq_and_mk_add_eq (linearIndependent_pair_of_not_mem_span he hx) he' hfe).choose
  else 0

private lemma rawMap_spec {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x : V} (hx : x ∉ K ∙ e) :
    ∃ (hx' : rawMap hf he he' hfe x ≠ 0) (hex' : e' + rawMap hf he he' hfe x ≠ 0),
      mk L (rawMap hf he he' hfe x) hx' = f (mk K x (fun h ↦ hx (h ▸ zero_mem _))) ∧
      mk L (e' + rawMap hf he he' hfe x) hex' =
        f (mk K (e + x)
          ((LinearIndependent.pair_add_right_iff.2
            (linearIndependent_pair_of_not_mem_span he hx)).ne_zero 1)) := by
  classical
  have hspec := (hf.exists_mk_eq_and_mk_add_eq
    (linearIndependent_pair_of_not_mem_span he hx) he' hfe).choose_spec
  have hdef : rawMap hf he he' hfe x =
      (hf.exists_mk_eq_and_mk_add_eq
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
    {x : V} (hx : x ∉ K ∙ e) (hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem _)) :
    mk L (rawMap hf he he' hfe x) (rawMap_ne_zero hf he he' hfe hx) = f (mk K x hx0) :=
  (rawMap_spec hf he he' hfe hx).2.2.1

private lemma add_rawMap_ne_zero {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x : V} (hx : x ∉ K ∙ e) : e' + rawMap hf he he' hfe x ≠ 0 :=
  (rawMap_spec hf he he' hfe hx).2.1

private lemma mk_add_rawMap {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x : V} (hx : x ∉ K ∙ e)
    (hex0 : e + x ≠ 0 := (LinearIndependent.pair_add_right_iff.2
      (linearIndependent_pair_of_not_mem_span he hx)).ne_zero 1) :
    mk L (e' + rawMap hf he he' hfe x) (add_rawMap_ne_zero hf he he' hfe hx) =
      f (mk K (e + x) hex0) :=
  (rawMap_spec hf he he' hfe hx).2.2.2

private lemma rawMap_add_of_linearIndependent {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x y : V} (h : LinearIndependent K ![e, x, y]) :
    rawMap hf he he' hfe (x + y) = rawMap hf he he' hfe x + rawMap hf he he' hfe y := by
  let g := rawMap hf he he' hfe
  have hx : x ∉ K ∙ e := by simpa using h.notMem_span_image (s := {0}) (x := 1) (by decide)
  have hy : y ∉ K ∙ e := by simpa using h.notMem_span_image (s := {0}) (x := 2) (by decide)
  have hxy : x + y ∉ K ∙ e := by
    simpa using (h.pair_smul_add_smul (a := 1) (b := 1) (.inl one_ne_zero)).notMem_span_image
      (s := {0}) (x := 1) (by decide)
  have htri : LinearIndependent L ![e', g x, g y] :=
    (hf.linearIndependent_triple_iff hfe (mk_rawMap hf he he' hfe hx)
      (mk_rawMap hf he he' hfe hy)).2 h
  obtain ⟨γ, δ, hγδ⟩ := Submodule.mem_span_pair.1 <|
    (hf.mem_span_pair_iff (mk_rawMap hf he he' hfe hx) (mk_rawMap hf he he' hfe hy)
      (mk_rawMap hf he he' hfe hxy)).2 (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩)
  have coeff_one {u v : V} (hu : u ∉ K ∙ e) (hv : v ∉ K ∙ e) (huv : u + v ∉ K ∙ e)
      (hli : LinearIndependent L ![e', g u, g v]) {c d : L}
      (hcd : c • g u + d • g v = g (u + v)) : c = 1 := by
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 <|
      (hf.mem_span_pair_iff (mk_add_rawMap hf he he' hfe hu)
        (mk_rawMap hf he he' hfe hv) (mk_add_rawMap hf he he' hfe huv)).2
        (Submodule.mem_span_pair.2 ⟨1, 1, by simp [add_assoc]⟩)
    have heq : α • e' + α • g u + β • g v = (1 : L) • e' + c • g u + d • g v := by
      simpa only [smul_add, one_smul, add_assoc, hcd] using hαβ
    obtain ⟨hα, hcα, -⟩ := hli.eq_of_triple heq
    exact hcα.symm.trans hα
  have hγ : γ = 1 := coeff_one hx hy hxy htri hγδ
  have htri' : LinearIndependent L ![e', g y, g x] :=
    (linearIndependent_equiv' (Equiv.swap (1 : Fin 3) 2) (by ext i; fin_cases i <;> rfl)).2 htri
  have hδ : δ = 1 := coeff_one hy hx (by rwa [add_comm]) htri' (by rw [add_comm, hγδ, add_comm])
  rw [← hγδ, hγ, hδ, one_smul, one_smul]

private lemma rawMap_add_of_not_mem_span {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {x y : V} (hx : x ∉ K ∙ e) (hy : y ∉ K ∙ e) (hxy : x + y ∉ K ∙ e) :
    rawMap hf he he' hfe (x + y) = rawMap hf he he' hfe x + rawMap hf he he' hfe y := by
  by_cases h : LinearIndependent K ![e, x, y]
  · exact rawMap_add_of_linearIndependent hf he he' hfe h
  have hex := linearIndependent_pair_of_not_mem_span he hx
  have hymem : y ∈ Submodule.span K {e, x} := by
    by_contra hy'
    exact h (LinearIndependent.triple_iff_pair_and_notMem_span.2 ⟨hex, hy'⟩)
  obtain ⟨z, hxz⟩ := exists_triple_of_pair hV hex
  have hyz : LinearIndependent K ![e, y, z] :=
    hxz.triple_of_mem_span_pair hymem (linearIndependent_pair_of_not_mem_span he hy)
  have hxyz : LinearIndependent K ![e, x + y, z] :=
    hxz.triple_of_mem_span_pair (add_mem (Submodule.subset_span (by simp)) hymem)
      (linearIndependent_pair_of_not_mem_span he hxy)
  have hxyz' : LinearIndependent K ![e, x, y + z] :=
    LinearIndependent.triple_iff_pair_and_notMem_span.2
      ⟨hex, (Submodule.add_mem_iff_right _ hymem).not.2
        (LinearIndependent.triple_iff_pair_and_notMem_span.1 hxz).2⟩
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
  have hz₁ : z₁ ∉ K ∙ e := by simpa using hz.notMem_span_image (s := {0}) (x := 1) (by decide)
  have hd : z₂ - z₁ ∉ K ∙ e := sub_not_mem_span_of_triple hz
  have haz₁ : a + z₁ ∉ K ∙ e := (Submodule.add_mem_iff_right _ ha).not.2 hz₁
  have haz₂ : a + z₂ ∉ K ∙ e :=
    (Submodule.add_mem_iff_right _ ha).not.2
      (by simpa using hz.notMem_span_image (s := {0}) (x := 2) (by decide))
  have h1 := rawMap_add_of_not_mem_span hf hV he he' hfe haz₁ hd
    (by simpa [add_assoc, add_sub_cancel] using haz₂)
  have h2 := rawMap_add_of_not_mem_span hf hV he he' hfe hz₁ hd
    (by simpa [add_sub_cancel] using
      (by simpa using hz.notMem_span_image (s := {0}) (x := 2) (by decide) : z₂ ∉ K ∙ e))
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
  have hz₁e := linearIndependent_pair_of_not_mem_span he hz₁
  have hz₂mem : z₂ ∈ Submodule.span K {e, z₁} := by
    by_contra hz₂'
    exact h (LinearIndependent.triple_iff_pair_and_notMem_span.2 ⟨hz₁e, hz₂'⟩)
  obtain ⟨z₃, hz₁₃⟩ := exists_triple_of_pair hV hz₁e
  have hz₂₃ : LinearIndependent K ![e, z₂, z₃] :=
    hz₁₃.triple_of_mem_span_pair hz₂mem (linearIndependent_pair_of_not_mem_span he hz₂)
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
  let g := rawMap hf he he' hfe
  obtain ⟨u, hzu⟩ := exists_triple_of_pair hV (linearIndependent_pair_of_not_mem_span he hz)
  have hu : u ∉ K ∙ e := by simpa using hzu.notMem_span_image (s := {0}) (x := 2) (by decide)
  have hmem_span {v : V} (hv : v ∉ K ∙ e) :
      fullMap hf hV he he' hfe a ∈ Submodule.span L {e', g v} := by
    have hav : a + v ∉ K ∙ e := (Submodule.add_mem_iff_right _ ha).not.2 hv
    have hav_mem : g (a + v) ∈ Submodule.span L {e', g v} :=
      (hf.mem_span_pair_iff hfe (mk_rawMap hf he he' hfe hv) (mk_rawMap hf he he' hfe hav)).2
        (add_mem (Submodule.span_mono (by simp) ha) (Submodule.subset_span (by simp)))
    rw [fullMap_of_mem hf hV he he' hfe ha hv]
    exact sub_mem hav_mem (Submodule.subset_span (by simp [g]))
  have htri : LinearIndependent L ![e', g z, g u] :=
    (hf.linearIndependent_triple_iff hfe (mk_rawMap hf he he' hfe hz)
      (mk_rawMap hf he he' hfe hu)).2 hzu
  have hmem_inter : fullMap hf hV he he' hfe a ∈ Submodule.span L {e'} := by
    have hinter := htri.span_image_inter ({0, 1} : Set (Fin 3)) ({0, 2} : Set (Fin 3))
    have hset : ({0, 1} : Set (Fin 3)) ∩ {0, 2} = {0} := by ext i; fin_cases i <;> simp
    rw [hset] at hinter
    simp only [Set.image_singleton, Set.image_pair, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hinter
    rw [hinter]
    exact ⟨hmem_span hz, hmem_span hu⟩
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 hmem_inter
  refine ⟨α, hα.symm, eq_add_of_sub_eq ?_⟩
  rw [← fullMap_of_mem hf hV he he' hfe ha hz, hα]

private lemma fullMap_mem_spec {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {a : V} (ha : a ∈ K ∙ e) (ha0 : a ≠ 0) :
    ∃ hfa0 : fullMap hf hV he he' hfe a ≠ 0,
      mk L (fullMap hf hV he he' hfe a) hfa0 = f (mk K a ha0) := by
  obtain ⟨z, hz⟩ := exists_not_mem_span_of_rank_ge_three hV e
  have haz : a + z ∉ K ∙ e := (Submodule.add_mem_iff_right _ ha).not.2 hz
  obtain ⟨α, hfa, hraw⟩ := fullMap_mem_eq_smul hf hV he he' hfe ha hz
  have hα : α ≠ 0 := by
    rintro rfl
    have heq' : rawMap hf he he' hfe (a + z) = rawMap hf he he' hfe z := by simpa using hraw
    have hmk : f (mk K (a + z) (fun h ↦ haz (h ▸ zero_mem _))) =
        f (mk K z (fun h ↦ hz (h ▸ zero_mem _))) := by
      rw [← mk_rawMap hf he he' hfe haz, ← mk_rawMap hf he he' hfe hz]
      exact mk_eq_mk_of_eq heq'
    obtain ⟨k, hk⟩ := (mk_eq_mk_iff' K _ _ _ _).1 (hf.injective hmk)
    have ha_eq : (k - 1) • z = a := by rw [sub_smul, one_smul, hk]; abel
    have hk1 : k - 1 ≠ 0 := fun h ↦ ha0 (by rw [← ha_eq, h, zero_smul])
    exact hz ((Submodule.smul_mem_iff _ hk1).1 (ha_eq ▸ ha))
  refine ⟨by rw [hfa]; exact smul_ne_zero hα he', ?_⟩
  rw [(mk_eq_mk_iff_mem_span ha0 he).2 ha, ← hfe]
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
    have hyz : y + z ∉ K ∙ e := (Submodule.add_mem_iff_right _ hy).not.2 hz
    rw [fullMap_of_mem hf hV he he' hfe (add_mem hx hy) hz,
      fullMap_of_mem hf hV he he' hfe hx hyz,
      fullMap_of_mem hf hV he he' hfe hy hz, add_assoc]
    abel
  · have hxy : x + y ∉ K ∙ e := (Submodule.add_mem_iff_right _ hx).not.2 hy
    rw [fullMap_of_not_mem hf hV he he' hfe hxy, fullMap_of_not_mem hf hV he he' hfe hy,
      fullMap_of_mem hf hV he he' hfe hx hy, sub_add_cancel]
  · have hxy : x + y ∉ K ∙ e := (Submodule.add_mem_iff_left _ hy).not.2 hx
    rw [fullMap_of_not_mem hf hV he he' hfe hxy, fullMap_of_not_mem hf hV he he' hfe hx,
      fullMap_of_mem hf hV he he' hfe hy hx, add_comm y x]
    abel
  · by_cases hxy : x + y ∈ K ∙ e
    · obtain ⟨z, hxz⟩ := exists_triple_of_pair hV (linearIndependent_pair_of_not_mem_span he hx)
      have hz : z ∉ K ∙ e := by simpa using hxz.notMem_span_image (s := {0}) (x := 2) (by decide)
      have hyz : y + z ∉ K ∙ e := fun h ↦
        sub_not_mem_span_of_triple hxz (by
          simpa [show y + z - (x + y) = z - x by abel] using sub_mem h hxy)
      have hxyz : x + (y + z) ∉ K ∙ e := by
        simpa [add_assoc] using (Submodule.add_mem_iff_right _ hxy).not.2 hz
      rw [fullMap_of_mem hf hV he he' hfe hxy hz, fullMap_of_not_mem hf hV he he' hfe hx,
        fullMap_of_not_mem hf hV he he' hfe hy, add_assoc,
        rawMap_add_of_not_mem_span hf hV he he' hfe hx hyz hxyz,
        rawMap_add_of_not_mem_span hf hV he he' hfe hy hz hyz]
      abel
    · rw [fullMap_of_not_mem hf hV he he' hfe hxy, fullMap_of_not_mem hf hV he he' hfe hx,
        fullMap_of_not_mem hf hV he he' hfe hy]
      exact rawMap_add_of_not_mem_span hf hV he he' hfe hx hy hxy

/-! ### Semilinearity helpers -/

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

private lemma fullMap_smul_all {f : ℙ K V → ℙ L W} (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V)
    {e : V} (he : e ≠ 0) {e' : W} (he' : e' ≠ 0) (hfe : mk L e' he' = f (mk K e he))
    {k : K} {c : L} (hc : fullMap hf hV he he' hfe (k • e) = c • fullMap hf hV he he' hfe e)
    (v : V) : fullMap hf hV he he' hfe (k • v) = c • fullMap hf hV he he' hfe v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [fullMap_zero]
  have h1 : (1 : Cardinal) < Module.rank K V :=
    lt_of_lt_of_le (by norm_cast : (1 : Cardinal) < (3 : ℕ)) hV
  obtain ⟨u, heu, hvu⟩ := TauCeti.exists_linearIndependent_pair_companion h1 he hv
  let gHom : V →+ W := AddMonoidHom.mk' (fullMap hf hV he he' hfe)
    (fullMap_add hf hV he he' hfe)
  let gkHom : V →+ W := AddMonoidHom.mk' (fun x ↦ fullMap hf hV he he' hfe (k • x))
    (fun x y ↦ by rw [smul_add, fullMap_add])
  have hfg : ∀ x, ∃ d : L, gkHom x = d • gHom x :=
    exists_smul_eq_of_preservesLines hf hV he he' hfe k
  have hgu : gkHom u = c • gHom u :=
    AddMonoidHom.apply_eq_smul_of_linearIndependent hfg
      ((hf.linearIndependent_pair_iff
        (mk_fullMap hf hV he he' hfe (heu.ne_zero 0))
        (mk_fullMap hf hV he he' hfe (heu.ne_zero 1))).2 heu) hc
  have huv : LinearIndependent K ![u, v] := LinearIndependent.pair_symm_iff.1 hvu
  exact AddMonoidHom.apply_eq_smul_of_linearIndependent hfg
    ((hf.linearIndependent_pair_iff
      (mk_fullMap hf hV he he' hfe (huv.ne_zero 0))
      (mk_fullMap hf hV he he' hfe (huv.ne_zero 1))).2 huv) hgu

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
  have hσ_surj : Function.Surjective σ :=
    (hmap.symm ▸ hf).surjective_ringHom hS_inj h1 (hmap ▸ hsurj)
  have : RingHomSurjective σ := ⟨hσ_surj⟩
  have hS_surj : Function.Surjective S := (surjective_map_iff hS_inj).1 (hmap ▸ hsurj)
  let σe : K ≃+* L := RingEquiv.ofBijective σ ⟨σ.injective, hσ_surj⟩
  have hσe : (σe : K →+* L) = σ := RingHom.ext fun _ ↦ rfl
  let Se : V →ₛₗ[(σe : K →+* L)] W :=
    { toFun := S
      map_add' := S.map_add'
      map_smul' := fun k v ↦ by rw [hσe]; exact S.map_smul' k v }
  refine ⟨σe, Se, ⟨hS_inj, hS_surj⟩, funext fun x ↦ ?_⟩
  induction x using Projectivization.ind with | h v hv =>
  rw [← hmap, map_mk, map_mk]
  exact mk_eq_mk_of_eq rfl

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

/-- Over a division ring with a unique ring automorphism (in particular over `ℝ`, by
`Real.ringHom_apply`), every line-preserving surjection between projective spaces of source rank
at least three is induced by a linear equivalence. -/
theorem exists_linearEquiv_of_preservesLines {W : Type*} [AddCommGroup W] [Module K W]
    [Subsingleton (K ≃+* K)] (hV : 3 ≤ Module.rank K V) {f : ℙ K V → ℙ K W}
    (hf : PreservesLines f) (hsurj : Function.Surjective f) :
    ∃ S : V ≃ₗ[K] W, map (S : V →ₗ[K] W) S.injective = f := by
  obtain ⟨σ, S, hS, hmap⟩ := exists_ringEquiv_of_preservesLines hV hf hsurj
  have hσ_eq : σ = RingEquiv.refl K := Subsingleton.elim σ (RingEquiv.refl K)
  have hσ : (σ : K →+* K) = RingHom.id K := RingHom.ext fun x ↦ by rw [hσ_eq]; rfl
  let S_lin : V →ₗ[K] W :=
    { toFun := S
      map_add' := S.map_add'
      map_smul' := fun k v ↦ by simp [hσ] }
  let e : V ≃ₗ[K] W := LinearEquiv.ofBijective S_lin hS
  refine ⟨e, funext fun x ↦ ?_⟩
  induction x using Projectivization.ind with | h v hv =>
  rw [← hmap, map_mk, map_mk]
  exact mk_eq_mk_of_eq (LinearEquiv.ofBijective_apply S_lin v)

end Main

end Projectivization
