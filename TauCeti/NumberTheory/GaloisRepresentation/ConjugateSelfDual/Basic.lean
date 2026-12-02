/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
public import Mathlib.Topology.Instances.Matrix

/-!
# Conjugate self-dual representations with a twist

Let `G` be a group with a topology and an automorphism `c` (for example, conjugation by a lift of
complex conjugation), `K` a topological commutative semiring, `χ : G →* K` a character and
`t ∈ ℕ`. A representation `R : G →* Mat_n(K)` is **conjugate self-dual with twist `t`** if it is
continuous, the trace form `(X, Y) ↦ tr (X Y)` (`TauCeti.traceBilinForm`) is nondegenerate on
the `K`-span of `R(G)`, and `tr R(g^c) = χ(g)^(t - 1) * tr R(g⁻¹)` for all `g`, where `t - 1` is
read as `0` when `t = 0` (natural subtraction).

## Main definitions

* `MonoidHom.diagonalRep`: the diagonal representation `⊕_{e < t} χ ^ e`.
* `TauCeti.ConjSelfDual.IsConjSelfDual`: conjugate self-duality with twist `t`.

## Main results

* `MonoidHom.trace_diagonalRep`: trace of `χ.diagonalRep t`.
* `MonoidHom.continuous_diagonalRep`: continuity of `χ.diagonalRep t` when `χ` is continuous and
  multiplication on `K` is continuous.
* `MonoidHom.diagonalRep_comp_ringHom`: post-composing `χ` with a ring homomorphism `ι : L →+* K`
  maps `χ.diagonalRep t` entrywise by `ι`.
* `MonoidHom.trace_diagonalRep_eq_pow_mul_trace_inv` and `MonoidHom.trace_diagonalRep_conj`:
  twisted trace self-duality for `χ.diagonalRep t`.
* `MonoidHom.span_range_diagonalRep_le` and `MonoidHom.map_mem_span_range_diagonalRep_comp`:
  inclusion in the diagonal matrices and transfer of span membership along `ι : L →+* K`.
* `MonoidHom.span_range_diagonalRep` and `MonoidHom.span_range_diagonalRep_comp`: if the powers
  `χ ^ e` for `e < t` are pairwise distinct over a field, then the image of `⊕_{e < t} χ ^ e`
  spans all diagonal matrices, and spanning transfers along any `ι : L →+* K`.
* `MonoidHom.traceBilinForm_restrict_span_range_diagonalRep_comp_nondegenerate`: for a character
  into a field of characteristic zero post-composed with any ring homomorphism `ι : L →+* K`, the
  trace form is nondegenerate on the `K`-span of the image of `⊕_{e < t} (ι ∘ χ) ^ e`.
* `MonoidHom.traceBilinForm_restrict_span_range_diagonalRep_nondegenerate`: over a commutative ring
  with no zero divisors, the trace form is nondegenerate on the `K`-span of the image of
  `⊕_{e < t} χ ^ e` when the powers `χ ^ e` for `e < t` are pairwise distinct.
* `TauCeti.ConjSelfDual.isConjSelfDual_diagonalRep`: over a commutative ring with no zero divisors
  and continuous multiplication, if `χ` is continuous, `χ(g^c) = χ(g)`, and the powers `χ ^ e`
  for `e < t` are pairwise distinct, then `⊕_{e < t} χ ^ e` is conjugate self-dual with twist `t`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207:
  `src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean`
  (`New.Selmer.IsConjSelfDual`), generalized here to an arbitrary group, automorphism and
  character.
-/

public section

noncomputable section

namespace MonoidHom

variable {G K L : Type*} {t : ℕ}

section DiagonalRep

variable [MulOneClass G] [CommSemiring K]

/-- The representation `⊕_{e < t} χ ^ e`, as a homomorphism to diagonal matrices. -/
def diagonalRep (χ : G →* K) (t : ℕ) : G →* Matrix (Fin t) (Fin t) K :=
  (Matrix.diagonalRingHom (Fin t) K).toMonoidHom.comp (MonoidHom.pi fun e : Fin t => χ ^ (e : ℕ))

/-- Pointwise evaluation of `MonoidHom.diagonalRep`. -/
@[simp]
theorem diagonalRep_apply (χ : G →* K) (g : G) :
    χ.diagonalRep t g = Matrix.diagonal fun e : Fin t => χ g ^ (e : ℕ) :=
  (rfl)

/-- The trace of `χ.diagonalRep t g` is the sum of the first `t` powers of `χ g`. -/
theorem trace_diagonalRep (χ : G →* K) (g : G) :
    (χ.diagonalRep t g).trace = ∑ e : Fin t, χ g ^ (e : ℕ) := by
  simp [diagonalRep_apply, Matrix.trace_diagonal]

/-- Every matrix in the `K`-span of `χ.diagonalRep t` is diagonal. -/
theorem span_range_diagonalRep_le (χ : G →* K) :
    Submodule.span K (Set.range (χ.diagonalRep t)) ≤
      LinearMap.range (Matrix.diagonalLinearMap (Fin t) K K) := by
  rw [Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact ⟨fun e => χ g ^ (e : ℕ), by simp [diagonalRep_apply]⟩

end DiagonalRep

/-- If `χ` is continuous into a topological commutative semiring with continuous multiplication,
then `χ.diagonalRep t` is continuous. -/
theorem continuous_diagonalRep [MulOneClass G] [CommSemiring K]
    [TopologicalSpace G] [TopologicalSpace K] [ContinuousMul K]
    (χ : G →* K) (hcont : Continuous χ) : Continuous (χ.diagonalRep t) :=
  (Continuous.matrix_diagonal (continuous_pi fun _ => hcont.pow _)).congr fun g =>
    (χ.diagonalRep_apply g).symm

/-- Post-composing a character with a ring homomorphism maps its diagonal power representation
entrywise by that homomorphism. -/
theorem diagonalRep_comp_ringHom [MulOneClass G] [CommSemiring L] [CommSemiring K]
    (χ : G →* L) (ι : L →+* K) (g : G) :
    ((ι : L →* K).comp χ).diagonalRep t g = (χ.diagonalRep t g).map ι := by
  simp [Matrix.diagonal_map]

/-- Applying a ring homomorphism `ι : L →+* K` entrywise maps the `L`-span of `χ.diagonalRep t`
into the `K`-span of `((ι : L →* K).comp χ).diagonalRep t`. -/
theorem map_mem_span_range_diagonalRep_comp [MulOneClass G] [CommSemiring L] [CommSemiring K]
    (χ : G →* L) (ι : L →+* K) {A : Matrix (Fin t) (Fin t) L}
    (hA : A ∈ Submodule.span L (Set.range (χ.diagonalRep t))) :
    A.map ι ∈ Submodule.span K (Set.range (((ι : L →* K).comp χ).diagonalRep t)) := by
  have hmaps : Set.MapsTo ι.toSemilinearMap.mapMatrix
      (Set.range (χ.diagonalRep t)) (Set.range (((ι : L →* K).comp χ).diagonalRep t)) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g, by rw [LinearMap.mapMatrix_apply, RingHom.coe_toSemilinearMap,
      ← χ.diagonalRep_comp_ringHom ι g]⟩
  simpa [LinearMap.mapMatrix_apply] using Submodule.mapsTo_span hmaps hA

/-- The trace of `χ.diagonalRep t` at `g` is `χ g ^ (t - 1)` times its trace at `g⁻¹`. -/
theorem trace_diagonalRep_eq_pow_mul_trace_inv [Group G] [CommSemiring K] (χ : G →* K) (g : G) :
    (χ.diagonalRep t g).trace = χ g ^ (t - 1) * (χ.diagonalRep t g⁻¹).trace := by
  have hmul : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [trace_diagonalRep, Finset.mul_sum]
  -- Reverse the summation order so index `e` pairs with `t - 1 - e`.
  rw [← Equiv.sum_comp Fin.revPerm fun e : Fin t => χ g ^ (e : ℕ)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : t - 1 = ((Fin.revPerm e : Fin t) : ℕ) + (e : ℕ) := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have := e.isLt
    omega
  rw [he, pow_add, mul_assoc, ← mul_pow, hmul, one_pow, mul_one]

/-- If `χ (c g) = χ g`, then the trace of `χ.diagonalRep t` satisfies the twisted conjugate
self-duality identity at `g`. -/
theorem trace_diagonalRep_conj [Group G] [CommSemiring K] {c : G → G} (χ : G →* K)
    {g : G} (hc : χ (c g) = χ g) :
    (χ.diagonalRep t (c g)).trace = χ g ^ (t - 1) * (χ.diagonalRep t g⁻¹).trace := by
  rw [trace_diagonalRep, hc, ← trace_diagonalRep, trace_diagonalRep_eq_pow_mul_trace_inv]

section FiberSpan

variable [MulOneClass G]

-- Diagonal projector onto the indices `e : Fin t` where `χ ^ e = ψ`.
private def fiberDiag [CommSemiring L] [Semiring K] [DecidableEq (G →* L)]
    (χ : G →* L) (t : ℕ) (ψ : G →* L) : Matrix (Fin t) (Fin t) K :=
  Matrix.diagonal fun e : Fin t => if χ ^ (e : ℕ) = ψ then (1 : K) else 0

-- Entrywise evaluation of `fiberDiag`.
private theorem fiberDiag_apply [CommSemiring L] [Semiring K] [DecidableEq (G →* L)]
    (χ : G →* L) (ψ : G →* L) (i j : Fin t) :
    fiberDiag (K := K) χ t ψ i j =
      if i = j then (if χ ^ (i : ℕ) = ψ then (1 : K) else 0) else 0 := by
  simp [fiberDiag, Matrix.diagonal_apply]

-- Applying a ring homomorphism entrywise maps `fiberDiag` over `K` to `fiberDiag` over `K'`.
private theorem fiberDiag_map {K' : Type*} [CommSemiring L] [Semiring K] [Semiring K']
    [DecidableEq (G →* L)] (χ : G →* L) (ι : K →+* K') (ψ : G →* L) :
    (fiberDiag (K := K) χ t ψ).map ι = fiberDiag (K := K') χ t ψ := by
  simp [fiberDiag, Matrix.diagonal_map (map_zero ι), apply_ite]

-- Decompose `((ι : L →* K).comp χ).diagonalRep t g` into the fiber projectors indexed by
-- distinct powers of `χ`.
private theorem diagonalRep_comp_eq_sum_fiberDiag [CommSemiring L] [CommSemiring K]
    [DecidableEq (G →* L)] (χ : G →* L) (ι : L →+* K) (g : G) :
    ((ι : L →* K).comp χ).diagonalRep t g =
      ∑ η : Finset.univ.image (fun e : Fin t => χ ^ (e : ℕ)),
        ι (η.val g) • fiberDiag (K := K) χ t η.val := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hmem : χ ^ (i : ℕ) ∈ Finset.univ.image fun e : Fin t => χ ^ (e : ℕ) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [Matrix.sum_apply, Finset.sum_eq_single ⟨χ ^ (i : ℕ), hmem⟩]
    · simp [fiberDiag_apply, map_pow]
    · intro b _ hb
      have hne : χ ^ (i : ℕ) ≠ b.val := fun h => hb (Subtype.ext h.symm)
      simp [fiberDiag_apply, hne]
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp [fiberDiag_apply, Matrix.sum_apply, hij]

-- Each fiber projector over a field `L` lies in `span L (range (χ.diagonalRep t))`, by Dedekind
-- independence on the distinct characters among `χ ^ e`.
private theorem mem_span_range_diagonalRep_fiberDiag [Field L] [DecidableEq (G →* L)]
    (χ : G →* L) {ψ : G →* L}
    (hψ : ψ ∈ Finset.univ.image fun e : Fin t => χ ^ (e : ℕ)) :
    fiberDiag (K := L) χ t ψ ∈ Submodule.span L (Set.range (χ.diagonalRep t)) := by
  let S : Finset (G →* L) := Finset.univ.image fun e : Fin t => χ ^ (e : ℕ)
  set T : (S → L) →ₗ[L] Matrix (Fin t) (Fin t) L :=
    Fintype.linearCombination L fun η : S => fiberDiag (K := L) χ t η.val
  set v : G → S → L := _root_.flip fun η : S => (η.val : G → L)
  have htop : Submodule.span L (Set.range v) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr
      ((linearIndependent_monoidHom G L).comp Subtype.val Subtype.val_injective)
  have hcomp : T ∘ v = χ.diagonalRep t := by
    funext g
    have hsum := diagonalRep_comp_eq_sum_fiberDiag (t := t) χ (RingHom.id L) g
    have hid : ((RingHom.id L : L →* L).comp χ) = χ := by ext x; simp
    rw [hid] at hsum
    simp only [RingHom.id_apply] at hsum
    rw [Function.comp_apply, Fintype.linearCombination_apply]
    exact hsum.symm
  have hmap : Submodule.map T (Submodule.span L (Set.range v)) =
      Submodule.span L (Set.range (χ.diagonalRep t)) := by
    rw [Submodule.map_span, ← Set.range_comp, hcomp]
  have hT : T (Pi.single ⟨ψ, hψ⟩ 1) = fiberDiag (K := L) χ t ψ := by
    rw [Fintype.linearCombination_apply_single, one_smul]
  rw [← hT, ← hmap, htop]
  exact ⟨Pi.single ⟨ψ, hψ⟩ 1, Submodule.mem_top, rfl⟩

-- The span of `χ.diagonalRep t` equals all diagonal matrices once it contains every diagonal unit.
private theorem span_range_diagonalRep_eq_of_single_mem [CommSemiring K] (χ : G →* K)
    (h : ∀ i : Fin t, Matrix.single i i (1 : K) ∈ Submodule.span K (Set.range (χ.diagonalRep t))) :
    Submodule.span K (Set.range (χ.diagonalRep t)) =
      LinearMap.range (Matrix.diagonalLinearMap (Fin t) K K) := by
  refine le_antisymm (χ.span_range_diagonalRep_le) ?_
  rw [← Submodule.map_top, ← (Pi.basisFun K (Fin t)).span_eq, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  simpa [Matrix.diagonalLinearMap_apply, Matrix.diagonal_single] using h i

/-- If the powers `χ ^ e`, `e < t`, are pairwise distinct over a field, then the images of
`χ.diagonalRep t` span all diagonal matrices. -/
theorem span_range_diagonalRep [Field K] (χ : G →* K)
    (hχ : Function.Injective fun e : Fin t => χ ^ (e : ℕ)) :
    Submodule.span K (Set.range (χ.diagonalRep t)) =
      LinearMap.range (Matrix.diagonalLinearMap (Fin t) K K) := by
  classical
  refine span_range_diagonalRep_eq_of_single_mem χ fun i => ?_
  have hmem : χ ^ (i : ℕ) ∈ Finset.univ.image fun e : Fin t => χ ^ (e : ℕ) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have heq : fiberDiag (K := K) χ t (χ ^ (i : ℕ)) = Matrix.single i i 1 := by
    rw [← Matrix.diagonal_single, fiberDiag]
    congr 1
    funext e
    simp [Pi.single_apply, hχ.eq_iff]
  exact heq ▸ mem_span_range_diagonalRep_fiberDiag χ hmem

/-- If the images of `χ.diagonalRep t` span all diagonal matrices over `L`, then after
post-composing `χ` with any ring homomorphism `ι : L →+* K`, the images of
`((ι : L →* K).comp χ).diagonalRep t` span all diagonal matrices over `K`. -/
theorem span_range_diagonalRep_comp [CommSemiring L] [CommSemiring K]
    (χ : G →* L) (ι : L →+* K)
    (hspan : Submodule.span L (Set.range (χ.diagonalRep t)) =
      LinearMap.range (Matrix.diagonalLinearMap (Fin t) L L)) :
    Submodule.span K (Set.range (((ι : L →* K).comp χ).diagonalRep t)) =
      LinearMap.range (Matrix.diagonalLinearMap (Fin t) K K) := by
  refine span_range_diagonalRep_eq_of_single_mem ((ι : L →* K).comp χ) fun i => ?_
  have hmem : Matrix.single i i (1 : L) ∈ Submodule.span L (Set.range (χ.diagonalRep t)) := by
    rw [hspan]
    exact ⟨Pi.single i 1, by simp [Matrix.diagonalLinearMap_apply, Matrix.diagonal_single]⟩
  simpa [Matrix.map_single, map_one] using χ.map_mem_span_range_diagonalRep_comp ι hmem

-- Transfer each fiber projector along a ring homomorphism `ι : L →+* K`.
private theorem mem_span_range_diagonalRep_comp_fiberDiag [Field L] [CommSemiring K]
    [DecidableEq (G →* L)] (χ : G →* L) (ι : L →+* K) {ψ : G →* L}
    (hψ : ψ ∈ Finset.univ.image fun e : Fin t => χ ^ (e : ℕ)) :
    fiberDiag (K := K) χ t ψ ∈
      Submodule.span K (Set.range (((ι : L →* K).comp χ).diagonalRep t)) :=
  fiberDiag_map χ ι ψ ▸
    χ.map_mem_span_range_diagonalRep_comp ι (mem_span_range_diagonalRep_fiberDiag χ hψ)

-- The `K`-span of `((ι : L →* K).comp χ).diagonalRep t` is contained in the span of the fiber
-- projectors.
private theorem span_range_diagonalRep_comp_le_fiberDiag [CommSemiring L] [CommSemiring K]
    [DecidableEq (G →* L)] (χ : G →* L) (ι : L →+* K) :
    Submodule.span K (Set.range (((ι : L →* K).comp χ).diagonalRep t)) ≤
      Submodule.span K (Set.range fun η : Finset.univ.image (fun e : Fin t => χ ^ (e : ℕ)) =>
        fiberDiag (K := K) χ t η.val) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, rfl⟩
  rw [diagonalRep_comp_eq_sum_fiberDiag χ ι g]
  exact Submodule.sum_mem _ fun η _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨η, rfl⟩)

-- Distinct fiber projectors are orthogonal under the trace pairing; self-pairing equals fiber size.
private theorem trace_fiberDiag_mul_fiberDiag [CommSemiring L] [CommSemiring K]
    [DecidableEq (G →* L)] (χ : G →* L) (ψ₁ ψ₂ : G →* L) :
    (fiberDiag (K := K) χ t ψ₁ * fiberDiag (K := K) χ t ψ₂).trace =
      if ψ₁ = ψ₂ then ((Finset.univ.filter fun e : Fin t => χ ^ (e : ℕ) = ψ₂).card : K)
      else 0 := by
  by_cases hEq : ψ₁ = ψ₂
  · subst hEq
    simp [fiberDiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Finset.sum_ite,
      Finset.filter_filter]
  · simp only [hEq, ↓reduceIte, fiberDiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_eq_zero fun e _ => by split_ifs <;> simp_all

-- Pairing a linear combination of fiber projectors with `fiberDiag χ t η` picks out `c η` times
-- the fiber cardinality.
private theorem trace_finsuppSum_fiberDiag_mul [CommSemiring L] [CommSemiring K]
    [DecidableEq (G →* L)] (χ : G →* L)
    (c : (Finset.univ.image fun e : Fin t => χ ^ (e : ℕ)) →₀ K)
    (η : Finset.univ.image fun e : Fin t => χ ^ (e : ℕ)) :
    (c.sum (fun η' a => a • fiberDiag (K := K) χ t η'.val) * fiberDiag (K := K) χ t η.val).trace =
      c η * ((Finset.univ.filter fun e : Fin t => χ ^ (e : ℕ) = η.val).card : K) := by
  rw [Finsupp.sum, Finset.sum_mul, Matrix.trace_sum]
  have hterm (η' : Finset.univ.image fun e : Fin t => χ ^ (e : ℕ)) :
      (c η' • fiberDiag (K := K) χ t η'.val * fiberDiag (K := K) χ t η.val).trace =
        if η' = η then
          c η * ((Finset.univ.filter fun e : Fin t => χ ^ (e : ℕ) = η.val).card : K)
        else 0 := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_fiberDiag_mul_fiberDiag]
    by_cases hEq : η' = η
    · subst hEq; simp
    · have hne : η'.val ≠ η.val := fun h => hEq (Subtype.ext h)
      simp [hEq, hne]
  simp_rw [hterm, Finset.sum_ite_eq']
  by_cases hmem : η ∈ c.support
  · simp [hmem]
  · simp [hmem, Finsupp.notMem_support_iff.mp hmem]

/-- For a character `χ` into a field of characteristic zero and any ring homomorphism `ι : L →+* K`
into a commutative semiring, the trace form is nondegenerate on the `K`-span of the image of
`((ι : L →* K).comp χ).diagonalRep t`, without requiring the powers of `χ` to be distinct. -/
theorem traceBilinForm_restrict_span_range_diagonalRep_comp_nondegenerate
    [Field L] [CharZero L] [CommSemiring K] (χ : G →* L) (ι : L →+* K) :
    ((TauCeti.traceBilinForm K (Fin t)).restrict
      (Submodule.span K
        (Set.range (((ι : L →* K).comp χ).diagonalRep t)))).Nondegenerate := by
  classical
  let S : Finset (G →* L) := Finset.univ.image fun e : Fin t => χ ^ (e : ℕ)
  let W := Submodule.span K (Set.range (((ι : L →* K).comp χ).diagonalRep t))
  have hsymm := (TauCeti.traceBilinForm_isSymm K (Fin t)).restrict W
  have hleft : ((TauCeti.traceBilinForm K (Fin t)).restrict W).SeparatingLeft := by
    rintro ⟨A, hA⟩ hrad
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (span_range_diagonalRep_comp_le_fiberDiag χ ι hA)
    have hc0 : ∀ η : S, c η = 0 := fun η => by
      have hpair := hrad ⟨fiberDiag (K := K) χ t η.val,
        mem_span_range_diagonalRep_comp_fiberDiag χ ι η.property⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        TauCeti.traceBilinForm_apply] at hpair
      rw [← hc, trace_finsuppSum_fiberDiag_mul] at hpair
      have hcard_pos : 0 < (Finset.univ.filter fun e : Fin t => χ ^ (e : ℕ) = η.val).card := by
        obtain ⟨e, -, he⟩ := Finset.mem_image.mp η.property
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
      have hunit : IsUnit ((Finset.univ.filter fun e : Fin t => χ ^ (e : ℕ) = η.val).card : K) := by
        have hL : IsUnit ((Finset.univ.filter fun e : Fin t => χ ^ (e : ℕ) = η.val).card : L) :=
          (Nat.cast_ne_zero.mpr hcard_pos.ne').isUnit
        simpa only [map_natCast] using hL.map ι
      exact hunit.mul_left_eq_zero.mp hpair
    refine Subtype.ext ?_
    simp only [Submodule.coe_zero]
    rw [← hc, Finsupp.sum, Finset.sum_eq_zero fun η _ => by simp [hc0 η]]
  exact ⟨hleft, fun y hy => hleft y fun x => hsymm.eq y x ▸ hy x⟩

end FiberSpan

/-- Over a commutative ring with no zero divisors, the trace form is nondegenerate on the `K`-span
of the image of `χ.diagonalRep t` when the powers `χ ^ e` for `e < t` are pairwise distinct. -/
theorem traceBilinForm_restrict_span_range_diagonalRep_nondegenerate
    [MulOneClass G] [CommRing K] [NoZeroDivisors K] (χ : G →* K)
    (hχ : Function.Injective fun e : Fin t => χ ^ (e : ℕ)) :
    ((TauCeti.traceBilinForm K (Fin t)).restrict
      (Submodule.span K (Set.range (χ.diagonalRep t)))).Nondegenerate := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact ⟨fun x _ => Subsingleton.elim x 0, fun y _ => Subsingleton.elim y 0⟩
  · have : IsDomain K := NoZeroDivisors.to_isDomain K
    let W := Submodule.span K (Set.range (χ.diagonalRep t))
    have hsymm := (TauCeti.traceBilinForm_isSymm K (Fin t)).restrict W
    have hleft : ((TauCeti.traceBilinForm K (Fin t)).restrict W).SeparatingLeft := by
      rintro ⟨A, hA⟩ hrad
      obtain ⟨x, hxA⟩ := χ.span_range_diagonalRep_le hA
      have hxdiag : A = Matrix.diagonal x := by
        simpa [Matrix.diagonalLinearMap_apply] using hxA.symm
      subst hxdiag
      refine Subtype.ext ?_
      have hlin : ∑ e : Fin t, x e • ((χ ^ (e : ℕ) : G →* K) : G → K) = 0 := by
        funext g
        have htrace : (Matrix.diagonal x * χ.diagonalRep t g).trace = 0 := by
          simpa using hrad ⟨χ.diagonalRep t g, Submodule.subset_span ⟨g, rfl⟩⟩
        rw [diagonalRep_apply, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] at htrace
        simpa [Finset.sum_apply] using htrace
      have hx := Fintype.linearIndependent_iff.mp
        ((linearIndependent_monoidHom G K).comp _ hχ) x hlin
      simp [funext hx]
    exact hsymm.isRefl.nondegenerate_iff_separatingLeft.mpr hleft

end MonoidHom

namespace TauCeti.ConjSelfDual

variable {G K : Type*} {n t : ℕ}

/-- A representation `R : G →* Mat_n(K)` is **conjugate self-dual with twist `t`** (relative to
the automorphism `c` and the character `χ`) if it is continuous, the trace form
`TauCeti.traceBilinForm` is nondegenerate on the span of its image, and
`tr R(g^c) = χ(g)^(t - 1) * tr R(g⁻¹)`. -/
structure IsConjSelfDual [Group G] [CommSemiring K] [TopologicalSpace G] [TopologicalSpace K]
    (c : G ≃* G) (χ : G →* K) (t : ℕ) (R : G →* Matrix (Fin n) (Fin n) K) : Prop where
  /-- The matrix representation `R` is continuous. -/
  continuous : Continuous R
  /-- The trace form `TauCeti.traceBilinForm` is nondegenerate on the `K`-span of `R(G)`. -/
  nondegenerate : ((TauCeti.traceBilinForm K (Fin n)).restrict
    (Submodule.span K (Set.range R))).Nondegenerate
  /-- Twisted conjugate self-duality on traces: `tr R(g^c) = χ(g)^(t - 1) * tr R(g⁻¹)`. -/
  trace_conj : ∀ g, (R (c g)).trace = χ g ^ (t - 1) * (R g⁻¹).trace

/-- Over a commutative ring with no zero divisors and continuous multiplication, the direct sum of
the first `t` powers of a continuous, conjugation-invariant character is conjugate self-dual when
those powers are distinct. -/
theorem isConjSelfDual_diagonalRep [Group G] [CommRing K] [NoZeroDivisors K]
    [TopologicalSpace G] [TopologicalSpace K] [ContinuousMul K]
    (c : G ≃* G) (χ : G →* K)
    (hcont : Continuous χ) (hc : ∀ g, χ (c g) = χ g)
    (hχ : Function.Injective fun e : Fin t => χ ^ (e : ℕ)) :
    IsConjSelfDual c χ t (χ.diagonalRep t) where
  continuous := χ.continuous_diagonalRep hcont
  nondegenerate := χ.traceBilinForm_restrict_span_range_diagonalRep_nondegenerate hχ
  trace_conj := fun g => χ.trace_diagonalRep_conj (hc g)

end TauCeti.ConjSelfDual
