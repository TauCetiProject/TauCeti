/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.SchurOrthogonality
import TauCeti.Analysis.Complex.Circle.BigOperators

/-!
# Riemann's theta relation for products of theta functions

Let `B k`, `k ∈ K`, be finitely many forms on a complex normed space `V` (continuous, real linear
in the first and complex linear in the second variable), `B'` such a form on a complex normed
space `W`, and let `A k : W → V` be continuous complex linear maps and `c k ∈ V` vectors. The
family `(A, c)` is a **Riemann tuple** from `B` to `B'` (`TauCeti.IsRiemannTuple`) if

`∑ k, B k (A k u, A k z) = B' (u, z)` and `∑ k, B k (A k u, c k) = 0` for all `u, z ∈ W`.

The first condition says that `B'` is the sum of the pull-backs of the `B k`, the second that the
affine map `z ↦ (A k z + c k)_k` has its translation part orthogonal to its linear part. Two
cases to keep in mind:

* a ring `R` with involution acting on `V` by `F`, with `F (star a)` the adjoint of `F (a)` for a
  form `B`, and elements `a k, b k ∈ R` with `∑ k, star (a k) * a k = r`, a natural number, and
  `∑ k, star (a k) * b k = 0`: then `(F (a k), F (b k) w)_k` is a Riemann tuple from `B` to
  `r • B` for every `w ∈ V` (`TauCeti.IsRiemannTuple.of_sum_star_mul`);
* `W = Vⁿ` with the form `r (B (u₁, z₁) + ⋯ + B (uₙ, zₙ))` and `A k u = ∑ i, m k i • u i` for an
  integral matrix `m` whose columns are pairwise orthogonal of square length `r`, with `c = 0`.
  For `n = 4` and `r = 4`, twice the orthogonal matrix with entries `±1/2` of Riemann's theta
  formula is such a matrix. This case is not formalized here.

For functions `f k : V → ℂ`, the **product along the tuple** is `z ↦ ∏ k, f k (A k z + c k)`.

* The twisted translation of the product is the product of the twisted translations: for data
  `D k` with forms `B k` and `D'` with form `B'`,
  `T'_u (z ↦ ∏ k, f k (A k z + c k)) = (z ↦ ∏ k, (T_(A k u) (f k)) (A k z + c k))`
  (`TauCeti.IsRiemannTuple.twistedTranslate_prod`). The corresponding normalized translations
  also distribute over the product when the linear maps intertwine the normalizing
  endomorphisms at `u` (`TauCeti.IsRiemannTuple.normalizedTranslate_prod`).
* If each `A k` maps the lattice `L` of `D'` into the lattice of `D k`, the semicharacter of `D'`
  is `l ↦ ∏ k, χ_k (A k l)`, and each `f k` is a theta function of `D k`, then the product is a
  theta function of `D'` (`TauCeti.IsRiemannTuple.prod_mem_thetaSpace`). When all
  semicharacters are the canonical ones `l ↦ exp (π i E (l, b l))` for endomorphisms intertwined
  on the lattice, the semicharacter condition holds automatically
  (`TauCeti.IsRiemannTuple.prod_mem_thetaSpace_of_semichar_eq_circleExp`).
* Along a Riemann tuple, the Riemann form of the target is the sum of the pulled-back Riemann
  forms (`TauCeti.IsRiemannTuple.riemannForm_eq_sum`).
* **Riemann's theta relation.** Let `D'` be positive, for a full lattice `L` in a
  finite-dimensional space, with theta functions of dimension `n`, and let `a : T → L^⊥` be a
  finite family whose classes modulo `L` are permuted by translation by every element of the dual
  `L^⊥`. For two Riemann tuples `(A, c)` and `(A', c')` to `B'`, with functions `f k` and `g j`
  whose products are theta functions of `D'`, and all `z, w ∈ W`,

  `n · ∑ s, (∏ j, (T_(-A' j a_s) (g j)) (A' j z + c' j)) · ∏ k, (T_(A k a_s) (f k)) (A k w + c k)`
  `= |T| · (∏ k, f k (A k z + c k)) · ∏ j, g j (A' j w + c' j)`

  (`TauCeti.AppellHumbertData.IsPositive.finrank_mul_sum_prod_twistedTranslate_mul_prod`). It
  exchanges the two tuples: the sum pairs the product along `(A', c')` at `z` of translates of the
  `g j` with the product along `(A, c)` at `w` of translates of the `f k`, and `n` times the sum
  equals `|T|` times the product of the `f k` along `(A, c)` at `z` times the product of the `g j`
  along `(A', c')` at `w`.

The relation is Schur orthogonality for the twisted translates of theta functions of `D'`
(`TauCeti.AppellHumbertData.IsPositive.finrank_mul_sum_twistedTranslate_mul_twistedTranslate`),
applied to the two products and rewritten with the first statement. When the `f k` and `g j` are
translates of one theta function, the translates on the left are of the same kind, and the
relation becomes an identity between products of such translates, of the kind of Riemann's theta
formula; this specialisation is not formalized here.

## Main declarations

* `TauCeti.IsRiemannTuple`: Riemann tuples of linear maps and vectors between forms.
* `TauCeti.IsRiemannTuple.of_sum_star_mul`: the Riemann tuples of a ring with involution acting
  with adjoints.
* `TauCeti.IsRiemannTuple.sum_apply_add_apply_div_two`: the exponents of the factors of
  automorphy add up along a Riemann tuple.
* `TauCeti.IsRiemannTuple.twistedTranslate_prod` and
  `TauCeti.IsRiemannTuple.normalizedTranslate_prod`: translation of a product along a Riemann
  tuple.
* `TauCeti.IsRiemannTuple.prod_mem_thetaSpace`: a product of theta functions along a Riemann
  tuple is a theta function.
* `TauCeti.AppellHumbertData.IsPositive.finrank_mul_sum_prod_twistedTranslate_mul_prod`:
  Riemann's theta relation for products along two Riemann tuples.

## References

* Compare `New.ThetaTori.ThetaTorus.IsRiemannTuple`, `New.ThetaTori.ThetaTorus.thetaProduct`,
  `New.ThetaTori.ThetaTorus.thetaShift_thetaProduct` and
  `New.ThetaTori.ThetaTorus.riemann_relation` (`Lib/Shimura/ThetaNormality/RiemannRelation`, in
  the folder `grh` of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), cited for
  the relation between products of theta coordinates of a theta torus; this file is about
  products of arbitrary functions along linear maps between forms.
* `TauCeti.IsRiemannTuple.prod_mem_thetaSpace_of_semichar_eq_circleExp` is adapted from the
  canonical-semicharacter variant in TauCetiProject/TauCeti#50680 by sqrt-of-2. That PR's
  normalized translation identity follows `New.Parameters.normalizedShift_prod_comp_of_mem_lattice`
  (`New/Derivatives/Vacuum/TightFrames.lean` in grh-lean at the same commit).
* C.-L. Chai, *Riemann's theta formula* (2014), Theorem 1.2.
* A. Nagano, *On Riemann type relations for theta functions on bounded symmetric domains of
  type I*, arXiv 2301.09243 (2023), Theorem 1.1.
* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966), 287–354,
  §3.
* G. Kempf, *Linear systems on abelian varieties*, Amer. J. Math. 111 (1989), 65–94.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapter 7 (equations for abelian varieties).
-/

public section

open Complex Module
open scoped Real

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {K : Type*} [Fintype K]

/-- A **Riemann tuple** from a family of forms `B k` on `V` to a form `B'` on `W`: continuous
complex linear maps `A k : W → V` and vectors `c k ∈ V` such that `B'` is the sum of the pull-backs
of the `B k` along the `A k`, and `∑ k, B k (A k u, c k) = 0` for all `u`. For the action `F` of a
ring with involution with adjoints for `B`, elements with `∑ k, star (a k) * a k = r` and
`∑ k, star (a k) * b k = 0` give the Riemann tuple `(F (a k), F (b k) w)` from `B` to `r • B`
(`TauCeti.IsRiemannTuple.of_sum_star_mul`). -/
@[mk_iff]
structure IsRiemannTuple (B : K → V →L[ℝ] V →L[ℂ] ℂ) (B' : W →L[ℝ] W →L[ℂ] ℂ)
    (A : K → W →L[ℂ] V) (c : K → V) : Prop where
  /-- `B'` is the sum of the pull-backs of the `B k` along the `A k`. -/
  sum_apply_map_map (u z : W) : ∑ k, B k (A k u) (A k z) = B' u z
  /-- The vectors `c k` are jointly orthogonal to the images of the `A k`. -/
  sum_apply_map (u : W) : ∑ k, B k (A k u) (c k) = 0

/-- **The Riemann tuples of a ring with involution.** Let a semiring `R` with a map `star` act on
`V` by `F`, with `F (star a)` the adjoint of `F (a)` for the form `B`, and let `a k, b k ∈ R`
satisfy `∑ k, star (a k) * a k = r`, a natural number, and `∑ k, star (a k) * b k = 0`. Then for
every `w ∈ V` the maps `F (a k)` and the vectors `F (b k) w` are a Riemann tuple from `B` to
`r • B`. -/
theorem IsRiemannTuple.of_sum_star_mul {R : Type*} [Semiring R] [Star R]
    {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ}
    (hadj : ∀ (a : R) (u v : V), B (F a u) v = B u (F (star a) v)) {a b : K → R} {r : ℕ}
    (ha : ∑ k, star (a k) * a k = r) (hb : ∑ k, star (a k) * b k = 0) (w : V) :
    IsRiemannTuple (fun _ ↦ B) (r • B) (fun k ↦ F (a k)) fun k ↦ F (b k) w := by
  have key (a' : K → R) (u z : V) :
      ∑ k, B (F (a k) u) (F (a' k) z) = B u (F (∑ k, star (a k) * a' k) z) := by
    simp only [hadj, map_sum, map_mul, sum_apply, mul_apply_eq_comp]
  exact ⟨fun u z ↦ by simp [key, ha], fun u ↦ by simp [key, hb]⟩

namespace IsRiemannTuple

/-- The exponents of the factors of automorphy along a Riemann tuple add up to the exponent for
`B'`: `∑ k, (B k (A k u, A k z + c k) + B k (A k u, A k u) / 2) = B' (u, z) + B' (u, u) / 2`. -/
theorem sum_apply_add_apply_div_two {B : K → V →L[ℝ] V →L[ℂ] ℂ} {B' : W →L[ℝ] W →L[ℂ] ℂ}
    {A : K → W →L[ℂ] V} {c : K → V} (h : IsRiemannTuple B B' A c) (u z : W) :
    ∑ k, (B k (A k u) (A k z + c k) + B k (A k u) (A k u) / 2) = B' u z + B' u u / 2 := by
  simp only [map_add, Finset.sum_add_distrib, ← Finset.sum_div, h.sum_apply_map_map,
    h.sum_apply_map, add_zero]

/-- Along a Riemann tuple, the Riemann form of the target is the sum of the pulled-back Riemann
forms. -/
theorem riemannForm_eq_sum {B : K → V →L[ℝ] V →L[ℂ] ℂ} {B' : W →L[ℝ] W →L[ℂ] ℂ}
    (h : IsRiemannTuple B B' A c) (u v : W) :
    B'.riemannForm u v = ∑ k, (B k).riemannForm (A k u) (A k v) := by
  simp only [ContinuousLinearMap.riemannForm_apply, ← h.sum_apply_map_map, ← Finset.sum_sub_distrib,
    Complex.im_sum, Finset.sum_div]

variable {M : K → Submodule ℤ V} {L : Submodule ℤ W} {D : ∀ k, AppellHumbertData (M k)}
  {D' : AppellHumbertData L} {A : K → W →L[ℂ] V} {c : K → V}

/-- **Twisted translation of a product along a Riemann tuple.** For a Riemann tuple `(A, c)` from
the forms of the data `D k` to the form of `D'`, the twisted translation for `D'` by `u` of the
product `z ↦ ∏ k, f k (A k z + c k)` is the product of the twisted translations for `D k` by
`A k u` of the factors. -/
theorem twistedTranslate_prod (h : IsRiemannTuple (fun k ↦ (D k).form) D'.form A c) (u : W)
    (f : K → V → ℂ) :
    D'.twistedTranslate u (fun z ↦ ∏ k, f k (A k z + c k)) =
      fun z ↦ ∏ k, (D k).twistedTranslate (A k u) (f k) (A k z + c k) := by
  ext z
  simp only [AppellHumbertData.twistedTranslate_apply, Finset.prod_mul_distrib, ← exp_sum,
    Finset.sum_neg_distrib]
  rw [h.sum_apply_add_apply_div_two u z]
  simp only [map_add, add_right_comm]

/-- Normalized translation distributes over a product along a Riemann tuple when the linear
maps intertwine the normalizing endomorphisms at the translation vector `u`. Neither `u` nor
its images need to be periods, and the functions can be arbitrary. -/
theorem normalizedTranslate_prod (h : IsRiemannTuple (fun k ↦ (D k).form) D'.form A c)
    (b : W →L[ℂ] W) (b' : K → V →L[ℂ] V) (u : W) (f : K → V → ℂ)
    (hb : ∀ k, A k (b u) = b' k (A k u)) :
    D'.normalizedTranslate b u (fun z ↦ ∏ k, f k (A k z + c k)) =
      fun z ↦ ∏ k, (D k).normalizedTranslate (b' k) (A k u) (f k) (A k z + c k) := by
  have hphase : (π * D'.riemannForm u (b u) : ℝ) =
      ∑ k, π * (D k).riemannForm (A k u) (b' k (A k u)) := by
    simp only [AppellHumbertData.riemannForm_eq_form_riemannForm, h.riemannForm_eq_sum, hb,
      Finset.mul_sum]
  funext z
  simp only [AppellHumbertData.normalizedTranslate_apply, h.twistedTranslate_prod, Pi.smul_apply,
    smul_eq_mul, hphase, Circle.coe_exp, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
    Finset.prod_inv_distrib, Finset.prod_mul_distrib]

/-- **A product of theta functions along a Riemann tuple is a theta function.** Let `(A, c)` be a
Riemann tuple from the forms of the data `D k` to the form of `D'`, such that each `A k` maps the
lattice `L` of `D'` into the lattice of `D k` and the semicharacter of `D'` is
`l ↦ ∏ k, χ_k (A k l)`. If each `f k` is a theta function of `D k`, then
`z ↦ ∏ k, f k (A k z + c k)` is a theta function of `D'`. -/
theorem prod_mem_thetaSpace (h : IsRiemannTuple (fun k ↦ (D k).form) D'.form A c)
    (hA : ∀ k, ∀ l ∈ L, A k l ∈ M k)
    (hχ : ∀ l : L, D'.semichar l = ∏ k, (D k).semichar ⟨A k l, hA k l l.property⟩) {f : K → V → ℂ}
    (hf : ∀ k, f k ∈ (D k).thetaSpace) :
    (fun z ↦ ∏ k, f k (A k z + c k)) ∈ D'.thetaSpace := by
  refine (AppellHumbertData.mem_thetaSpace_iff _).mpr ⟨?_, fun l z ↦ ?_⟩
  · classical
    have hd (k : K) : Differentiable ℂ fun z ↦ f k (A k z + c k) :=
      (AppellHumbertData.differentiable_of_mem_thetaSpace (hf k)).comp
        ((A k).differentiable.add_const (c k))
    exact fun z ↦ (HasFDerivAt.finsetProd fun k _ ↦ (hd k z).hasFDerivAt).differentiableAt
  have hk (k : K) : f k (A k (z + l) + c k) =
      (D k).factor ⟨A k l, hA k l l.property⟩ (A k z + c k) * f k (A k z + c k) := by
    rw [← AppellHumbertData.apply_add_of_mem_thetaSpace (hf k), map_add, add_right_comm]
  have hχ' : (D'.semichar l : ℂ) = ∏ k, ((D k).semichar ⟨A k l, hA k l l.property⟩ : ℂ) := by
    rw [hχ]
    exact map_prod Circle.coeHom _ _
  simp only [hk, AppellHumbertData.factor_def, Finset.prod_mul_distrib, ← exp_sum, hχ']
  rw [h.sum_apply_add_apply_div_two l z]

/-- **Theta products along a Riemann tuple, canonical semicharacters.** Let `(A, c)` be a Riemann
tuple with each `A k` mapping the lattice of `D'` into that of `D k` and intertwining `b` with
`b' k` on the lattice. If the semicharacters of `D'` and of the `D k` are the canonical ones
`l ↦ exp (π i E (l, b l))`, a product of theta functions along the tuple is a theta function
of `D'`. -/
theorem prod_mem_thetaSpace_of_semichar_eq_circleExp
    (h : IsRiemannTuple (fun k ↦ (D k).form) D'.form A c)
    (hA : ∀ k, ∀ l ∈ L, A k l ∈ M k) (b : W →L[ℂ] W) (b' : K → V →L[ℂ] V)
    (hb : ∀ k, ∀ l ∈ L, A k (b l) = b' k (A k l))
    (hD' : ∀ l : L, D'.semichar l = Circle.exp (π * D'.riemannForm l (b l)))
    (hD : ∀ k (l : L), (D k).semichar ⟨A k l, hA k l l.property⟩ =
      Circle.exp (π * (D k).riemannForm (A k l) (b' k (A k l))))
    {f : K → V → ℂ} (hf : ∀ k, f k ∈ (D k).thetaSpace) :
    (fun z ↦ ∏ k, f k (A k z + c k)) ∈ D'.thetaSpace := by
  refine h.prod_mem_thetaSpace hA (fun l ↦ Subtype.ext ?_) hf
  rw [hD', AppellHumbertData.riemannForm_eq_form_riemannForm, h.riemannForm_eq_sum,
    Finset.mul_sum]
  simp only [Circle.coe_prod, hD, fun k ↦ hb k l l.property, Circle.coe_exp, ofReal_sum,
    Finset.sum_mul, exp_sum, AppellHumbertData.riemannForm_eq_form_riemannForm]

end IsRiemannTuple

namespace AppellHumbertData

variable {M : K → Submodule ℤ V} {L : Submodule ℤ W} {D : ∀ k, AppellHumbertData (M k)}
  {D' : AppellHumbertData L} {A : K → W →L[ℂ] V} {c : K → V}
  {K' : Type*} [Fintype K'] {M' : K' → Submodule ℤ V} {E : ∀ j, AppellHumbertData (M' j)}
  {A' : K' → W →L[ℂ] V} {c' : K' → V}

/-- **Riemann's theta relation for products along two Riemann tuples.** Let `D'` be a positive
Appell–Humbert datum for a full lattice `L`, with space of theta functions of dimension `n`, and
let `a : T → L^⊥` be a finite family such that translation by every `t ∈ L^⊥` permutes the
classes of the `a_s` modulo `L`. Let `(A, c)` and `(A', c')` be Riemann tuples to the form of `D'`,
from the forms of data `D k` and `E j`, and let `f k`, `g j` be functions whose products
`z ↦ ∏ k, f k (A k z + c k)` and `z ↦ ∏ j, g j (A' j z + c' j)` are theta functions of `D'`. Then
for all `z, w`,
`n · ∑ s, (∏ j, (T_(-A' j a_s) (g j)) (A' j z + c' j)) · ∏ k, (T_(A k a_s) (f k)) (A k w + c k)`
is `|T| · (∏ k, f k (A k z + c k)) · ∏ j, g j (A' j w + c' j)`. -/
theorem IsPositive.finrank_mul_sum_prod_twistedTranslate_mul_prod [FiniteDimensional ℂ W]
    [DiscreteTopology L] [IsZLattice ℝ L] (hD' : D'.IsPositive) {T : Type*} [Fintype T]
    (a : T → D'.riemannForm.dualSubmodule L)
    (ha : ∀ t : D'.riemannForm.dualSubmodule L, ∃ e : Equiv.Perm T,
      ∀ s, (t : W) + a s - a (e s) ∈ L)
    (hp : IsRiemannTuple (fun k ↦ (D k).form) D'.form A c)
    (hq : IsRiemannTuple (fun j ↦ (E j).form) D'.form A' c') {f : K → V → ℂ} {g : K' → V → ℂ}
    (hf : (fun z ↦ ∏ k, f k (A k z + c k)) ∈ D'.thetaSpace)
    (hg : (fun z ↦ ∏ j, g j (A' j z + c' j)) ∈ D'.thetaSpace) (z w : W) :
    (finrank ℂ D'.thetaSpace : ℂ) *
        ∑ s, (∏ j, (E j).twistedTranslate (-A' j (a s)) (g j) (A' j z + c' j)) *
          ∏ k, (D k).twistedTranslate (A k (a s)) (f k) (A k w + c k) =
      Fintype.card T * (∏ k, f k (A k z + c k)) * ∏ j, g j (A' j w + c' j) := by
  simpa only [hp.twistedTranslate_prod, hq.twistedTranslate_prod, map_neg] using
    hD'.finrank_mul_sum_twistedTranslate_mul_twistedTranslate a ha hf hg z w

end AppellHumbertData

end TauCeti
