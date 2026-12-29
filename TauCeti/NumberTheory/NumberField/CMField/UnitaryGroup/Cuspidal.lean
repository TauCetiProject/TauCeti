/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Functions on the finite adelic unitary group that are cuspidal at a split place

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` the finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup E ι`), and `w` a split finite place (`conj w ≠ w`), with
ring of integers `𝒪_w`, residue field `k_w` and the embedding
`ι_w : GL_n(E_w) → G_f` (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`). For a set `T` of
coordinates, neither empty nor everything, with coordinate projector `p_T` (the diagonal matrix
`diagonal (T.indicator 1)`), the matrices `1 + p_T Z (1 - p_T)` (`IsIdempotentElem.radicalHom`)
form the unipotent radical `N_T(k)` of the parabolic subgroup of `GL_n(k)` stabilising the span of
the coordinates in `T`.

A function `φ` on `G_f` is **cuspidal at `w`** (`TauCeti.IsCuspidalAt hw φ`) if for every such `T`,
every `t ∈ GL_n(k_w)`, every map `ℓ : M_n(k_w) → GL_n(𝒪_w)` whose reduction modulo `w` is
`Z ↦ (1 + p_T Z (1 - p_T)) t`, and every `g ∈ G_f`,

`∑_{Z ∈ M_n(k_w)} φ(g · ι_w(ℓ(Z))) = 0`.

So every left translate of `φ` has sum zero over every lifted coset `N_T(k_w) t` read at `w`; the
sum runs over all of `M_n(k_w)`, which is finite and meets each element of `N_T(k_w) t` equally
often. This is the local condition imposed at a split place on the test functions of the comparison
of traces: an invariant distribution supported on the elements whose characteristic polynomial at
`w` has coprime factors vanishes on such test functions. The values may lie in any additive
commutative monoid.

## Main definitions

* `TauCeti.IsCuspidalAt hw φ`: `φ` is cuspidal at the split place `w`.

## Main results

* `TauCeti.isCuspidalAt_zero`, `TauCeti.IsCuspidalAt.add`, `TauCeti.IsCuspidalAt.sum`,
  `TauCeti.IsCuspidalAt.map`, `TauCeti.IsCuspidalAt.smul`, `TauCeti.IsCuspidalAt.neg`,
  `TauCeti.IsCuspidalAt.sub`: cuspidal functions are closed under sums, additive maps of the
  values, scalar multiples and differences.
* `TauCeti.IsCuspidalAt.smul_of_const_on_lifts`: a pointwise scalar multiple of a cuspidal
  function is cuspidal if the multiplier is constant on each lifted radical coset.
* `TauCeti.IsCuspidalAt.smul_of_rightInvariant`: a pointwise scalar multiple of a cuspidal
  function is cuspidal if the multiplier is right invariant under the integral split subgroup.
* `TauCeti.IsCuspidalAt.comp_mul_left`: left translates of cuspidal functions are cuspidal.
* `TauCeti.IsCuspidalAt.indicator`: restricting a cuspidal function to a set stable under right
  translation by `ι_w(GL_n(E_w))` gives a cuspidal function.
* `TauCeti.IsCuspidalAt.convIndicator_mul`: if `a ⋆ 1_U` is cuspidal at `w`, so is
  `(b * a) ⋆ 1_U` for every `b` in the group algebra.
* `TauCeti.isCuspidalAt_of_forall_exists`: for a function invariant on the right under
  `ι_w(ker(GL_n(𝒪_w) → GL_n(k_w)))`, one lift `ℓ` for each `T`, `t` and `g` suffices.
* `TauCeti.IsCuspidalAt.finsum_radicalHom_mul_eq_zero`: for an entrywise lift `s` of matrices from
  `k_w` to `𝒪_w` and every `k ∈ GL_n(𝒪_w)`, the right translates of a cuspidal function by
  `ι_w((1 + p_T s(Z) (1 - p_T)) k)` sum to zero over `Z ∈ M_n(k_w)`.
* `TauCeti.isCuspidalAt_of_subsingleton`: for `n ≤ 1` there is no admissible `T`, and every
  function is cuspidal.

## References

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, for
  test functions cuspidal at a place in the simple trace formula.

The definition and the statements `TauCeti.IsCuspidalAt.finsum_radicalHom_mul_eq_zero` and
`TauCeti.IsCuspidalAt.convIndicator_mul` follow `New.IsCuspidalAt`,
`New.IsCuspidalAt.exists_sum_translate_eq_zero` and `New.IsCuspidalAt.convIndicator_mul` of
[ShortProof], grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), file `src/Lib/Adelic/TraceFormula/TestFunction.lean`, as do the coordinate
projector (`New.coordProjector`) and the naturality of the radical under reduction
(`New.map_radicalHom_coordProjector`).
-/

public section

noncomputable section

open IsDedekindDomain NumberField Matrix Multiplicative IsLocalRing MonoidAlgebra

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} {M : Type*} [AddCommMonoid M]

/-- A function `φ` on the finite adelic unitary group `G_f` is **cuspidal at the split place
`w`** if, for every set `T` of coordinates that is neither empty nor everything, every
`t ∈ GL_n(k_w)` and every map `ℓ : M_n(k_w) → GL_n(𝒪_w)` whose reduction modulo `w` is
`Z ↦ (1 + p_T Z (1 - p_T)) t` (with `p_T = diagonal (T.indicator 1)` the coordinate projector),
the sum of `φ(g · ι_w(ℓ(Z)))` over all `Z ∈ M_n(k_w)` vanishes for every `g ∈ G_f`. Here
`ι_w = ofSplitPlace E ι w hw`, and `M_n(k_w)` is finite. -/
def IsCuspidalAt (hw : w.conjPlace ≠ w) (φ : finiteAdelicUnitaryGroup E ι → M) : Prop :=
  ∀ T : Set ι, T.Nonempty → T ≠ Set.univ →
    ∀ (t : GL ι (ResidueField (w.adicCompletionIntegers E)))
      (ℓ : Matrix ι ι (ResidueField (w.adicCompletionIntegers E)) →
        GL ι (w.adicCompletionIntegers E)),
      (∀ Z, GeneralLinearGroup.map (residue _) (ℓ Z) =
        (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) →
      ∀ g, ∑ᶠ Z, φ (g * finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
        (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype (ℓ Z))) = 0

variable {hw : w.conjPlace ≠ w} {φ ψ : finiteAdelicUnitaryGroup E ι → M}

/-- Unfolding `TauCeti.IsCuspidalAt`. -/
theorem isCuspidalAt_iff : IsCuspidalAt hw φ ↔
    ∀ T : Set ι, T.Nonempty → T ≠ Set.univ →
      ∀ (t : GL ι (ResidueField (w.adicCompletionIntegers E)))
        (ℓ : Matrix ι ι (ResidueField (w.adicCompletionIntegers E)) →
          GL ι (w.adicCompletionIntegers E)),
        (∀ Z, GeneralLinearGroup.map (residue _) (ℓ Z) =
          (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) →
        ∀ g, ∑ᶠ Z, φ (g * finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
          (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype (ℓ Z))) = 0 :=
  Iff.rfl

/-! ### Closure properties -/

/-- The zero function is cuspidal. -/
@[simp]
theorem isCuspidalAt_zero : IsCuspidalAt hw (0 : finiteAdelicUnitaryGroup E ι → M) :=
  fun _ _ _ _ _ _ _ ↦ by simp

/-- The sum of two cuspidal functions is cuspidal. -/
theorem IsCuspidalAt.add (hφ : IsCuspidalAt hw φ) (hψ : IsCuspidalAt hw ψ) :
    IsCuspidalAt hw (φ + ψ) := fun T hT hT' t ℓ hℓ g ↦ by
  simp only [Pi.add_apply]
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _), hφ T hT hT' t ℓ hℓ g,
    hψ T hT hT' t ℓ hℓ g, add_zero]

/-- A finite sum of cuspidal functions is cuspidal. -/
theorem IsCuspidalAt.sum {α : Type*} {s : Finset α} {φ : α → finiteAdelicUnitaryGroup E ι → M}
    (hφ : ∀ a ∈ s, IsCuspidalAt hw (φ a)) : IsCuspidalAt hw (∑ a ∈ s, φ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hφ a (s.mem_insert_self a)).add (ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))

/-- Composing a cuspidal function with an additive map of the values gives a cuspidal function. -/
theorem IsCuspidalAt.map {N F : Type*} [AddCommMonoid N] [FunLike F M N] [AddMonoidHomClass F M N]
    (hφ : IsCuspidalAt hw φ) (f : F) : IsCuspidalAt hw (f ∘ φ) := fun T hT hT' t ℓ hℓ g ↦ by
  simp only [Function.comp_apply]
  rw [← map_finsum f (Set.toFinite _), hφ T hT hT' t ℓ hℓ g, map_zero]

/-- A scalar multiple of a cuspidal function is cuspidal. -/
theorem IsCuspidalAt.smul {R : Type*} [DistribSMul R M] (hφ : IsCuspidalAt hw φ) (c : R) :
    IsCuspidalAt hw (c • φ) :=
  hφ.map (DistribSMul.toAddMonoidHom M c)

/-- Pointwise scalar multiplication preserves cuspidality if the multiplier is constant
on the arguments of each lifted radical sum in the cuspidality condition. -/
theorem IsCuspidalAt.smul_of_const_on_lifts {R : Type*} [DistribSMul R M]
    (hφ : IsCuspidalAt hw φ) {c : finiteAdelicUnitaryGroup E ι → R}
    (hc : ∀ (T : Set ι), T.Nonempty → T ≠ Set.univ →
      ∀ (t : GL ι (ResidueField (w.adicCompletionIntegers E)))
        (ℓ : Matrix ι ι (ResidueField (w.adicCompletionIntegers E)) →
          GL ι (w.adicCompletionIntegers E)),
        (∀ Z, GeneralLinearGroup.map (residue _) (ℓ Z) =
          (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) →
        ∀ (g : finiteAdelicUnitaryGroup E ι) Z,
          c (g * (integralAdelicUnitaryGroup.ofSplitPlace E ι w hw (ℓ Z) :
            finiteAdelicUnitaryGroup E ι)) =
          c (g * (integralAdelicUnitaryGroup.ofSplitPlace E ι w hw (ℓ 0) :
            finiteAdelicUnitaryGroup E ι))) :
    IsCuspidalAt hw (fun g ↦ c g • φ g) := by
  refine isCuspidalAt_iff.mpr fun T hT hT' t ℓ hℓ g ↦ ?_
  simpa only [Pi.smul_apply, ← integralAdelicUnitaryGroup.coe_ofSplitPlace, hc T hT hT' t ℓ hℓ g]
    using isCuspidalAt_iff.mp
      (hφ.smul (c (g * (integralAdelicUnitaryGroup.ofSplitPlace E ι w hw (ℓ 0) :
        finiteAdelicUnitaryGroup E ι)))) T hT hT' t ℓ hℓ g

/-- Pointwise scalar multiplication by a function invariant under right translation by the
image of `GL_n(𝒪_w)` preserves cuspidality at `w`. -/
theorem IsCuspidalAt.smul_of_rightInvariant {R : Type*} [DistribSMul R M]
    (hφ : IsCuspidalAt hw φ) {c : finiteAdelicUnitaryGroup E ι → R}
    (hc : ∀ (g : finiteAdelicUnitaryGroup E ι) (k : GL ι (w.adicCompletionIntegers E)),
      c (g * (integralAdelicUnitaryGroup.ofSplitPlace E ι w hw k :
        finiteAdelicUnitaryGroup E ι)) = c g) :
    IsCuspidalAt hw (fun g ↦ c g • φ g) := by
  refine hφ.smul_of_const_on_lifts fun _ _ _ _ ℓ _ g Z ↦ ?_
  exact (hc g (ℓ Z)).trans (hc g (ℓ 0)).symm

/-- The negative of a cuspidal function is cuspidal. -/
theorem IsCuspidalAt.neg {M : Type*} [AddCommGroup M] {φ : finiteAdelicUnitaryGroup E ι → M}
    (hφ : IsCuspidalAt hw φ) : IsCuspidalAt hw (-φ) :=
  hφ.map (negAddMonoidHom : M →+ M)

/-- The difference of two cuspidal functions is cuspidal. -/
theorem IsCuspidalAt.sub {M : Type*} [AddCommGroup M] {φ ψ : finiteAdelicUnitaryGroup E ι → M}
    (hφ : IsCuspidalAt hw φ) (hψ : IsCuspidalAt hw ψ) : IsCuspidalAt hw (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- A left translate `x ↦ φ (g₀ * x)` of a cuspidal function is cuspidal. -/
theorem IsCuspidalAt.comp_mul_left (hφ : IsCuspidalAt hw φ) (g₀ : finiteAdelicUnitaryGroup E ι) :
    IsCuspidalAt hw fun x ↦ φ (g₀ * x) := fun T hT hT' t ℓ hℓ g ↦ by
  simpa only [mul_assoc] using hφ T hT hT' t ℓ hℓ (g₀ * g)

/-- Restricting a function cuspidal at `w` to a set stable under right translation by the elements
of `GL_n(E_w)` gives a function cuspidal at `w`. -/
theorem IsCuspidalAt.indicator {φ : finiteAdelicUnitaryGroup E ι → M} (hφ : IsCuspidalAt hw φ)
    {s : Set (finiteAdelicUnitaryGroup E ι)}
    (hs : ∀ g x, g * finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw x ∈ s ↔ g ∈ s) :
    IsCuspidalAt hw (s.indicator φ) := by
  refine isCuspidalAt_iff.2 fun T hT hT' t ℓ hℓ g ↦ ?_
  by_cases hg : g ∈ s
  · simpa [Set.indicator, hs, hg] using isCuspidalAt_iff.1 hφ T hT hT' t ℓ hℓ g
  · simp [Set.indicator, hs, hg]

/-- If the test function `a ⋆ 1_U` of an element `a` of the group algebra is cuspidal at `w`, so is
`(b * a) ⋆ 1_U` for every `b`: it is a linear combination of left translates of `a ⋆ 1_U`. -/
theorem IsCuspidalAt.convIndicator_mul {R : Type*} [Semiring R]
    {U : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    {hU : IsCompact (U : Set (finiteAdelicUnitaryGroup E ι))}
    {a : R[finiteAdelicUnitaryGroup E ι]}
    (ha : IsCuspidalAt hw ⇑(convIndicator R U hU a).val) (b : R[finiteAdelicUnitaryGroup E ι]) :
    IsCuspidalAt hw ⇑(convIndicator R U hU (b * a)).val := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b b' hb hb' =>
    simpa only [add_mul, map_add, Submodule.coe_add, FunLike.coe_add] using hb.add hb'
  | single g c =>
    -- `(c g * a) ⋆ 1_U` is `c` times the left translate `x ↦ (a ⋆ 1_U) (g⁻¹ * x)`.
    convert (ha.comp_mul_left g⁻¹).map (AddMonoidHom.mulLeft c) using 1
    exact funext (convIndicator_single_mul_apply g c a)

/-- For `n ≤ 1` there is no set of coordinates that is neither empty nor everything, so every
function is cuspidal at `w`. -/
theorem isCuspidalAt_of_subsingleton [Subsingleton ι] (φ : finiteAdelicUnitaryGroup E ι → M) :
    IsCuspidalAt hw φ :=
  fun _ hT hT' ↦ absurd hT.eq_univ hT'

/-! ### Changing the lift -/

/-- **One lift suffices.** Let `φ` be invariant on the right under `ι_w(k)` for every `k` in the
kernel of the reduction `GL_n(𝒪_w) → GL_n(k_w)`. If for every admissible `T`, every
`t ∈ GL_n(k_w)` and every `g` some map `ℓ` lifting `Z ↦ (1 + p_T Z (1 - p_T)) t` has
`∑_Z φ(g · ι_w(ℓ(Z))) = 0`, then `φ` is cuspidal at `w`: the sum does not depend on the lift. -/
theorem isCuspidalAt_of_forall_exists
    (hinv : ∀ (x : finiteAdelicUnitaryGroup E ι) (k : GL ι (w.adicCompletionIntegers E)),
      GeneralLinearGroup.map (residue _) k = 1 →
        φ (x * finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
          (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype k)) = φ x)
    (h : ∀ T : Set ι, T.Nonempty → T ≠ Set.univ →
      ∀ (t : GL ι (ResidueField (w.adicCompletionIntegers E))) (g : finiteAdelicUnitaryGroup E ι),
        ∃ ℓ : Matrix ι ι (ResidueField (w.adicCompletionIntegers E)) →
            GL ι (w.adicCompletionIntegers E),
          (∀ Z, GeneralLinearGroup.map (residue _) (ℓ Z) =
            (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) ∧
          ∑ᶠ Z, φ (g * finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
            (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype (ℓ Z))) = 0) :
    IsCuspidalAt hw φ := by
  intro T hT hT' t ℓ' hℓ' g
  obtain ⟨ℓ, hℓ, hsum⟩ := h T hT hT' t g
  refine (finsum_congr fun Z ↦ ?_).trans hsum
  -- `ℓ' Z = ℓ Z * k` with `k = (ℓ Z)⁻¹ * ℓ' Z` reducing to `1`.
  have hk : GeneralLinearGroup.map (residue _) ((ℓ Z)⁻¹ * ℓ' Z) = 1 := by
    rw [map_mul, map_inv, hℓ, hℓ', inv_mul_cancel]
  refine Eq.trans ?_ (hinv _ _ hk)
  rw [mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel_left]

/-! ### Sums over a fixed lift of the radical -/

/-- **Vanishing sums over the lifted radical.** Let `φ` be cuspidal at `w`, `T` a set of
coordinates that is neither empty nor everything, and `s : M_n(k_w) → M_n(𝒪_w)` an entrywise lift
of matrices. Then for every `k ∈ GL_n(𝒪_w)` and every `g`, the values
`φ(g · ι_w((1 + p_T s(Z) (1 - p_T)) k))` sum to zero over `Z ∈ M_n(k_w)`. -/
theorem IsCuspidalAt.finsum_radicalHom_mul_eq_zero (hφ : IsCuspidalAt hw φ) {T : Set ι}
    (hT : T.Nonempty) (hT' : T ≠ Set.univ)
    {s : Matrix ι ι (ResidueField (w.adicCompletionIntegers E)) →
      Matrix ι ι (w.adicCompletionIntegers E)}
    (hs : ∀ Z, (s Z).map (residue _) = Z) (k : GL ι (w.adicCompletionIntegers E))
    (g : finiteAdelicUnitaryGroup E ι) :
    ∑ᶠ Z, φ (g * finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
      (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype
        ((isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd (s Z)) * k))) = 0 := by
  refine hφ T hT hT' (GeneralLinearGroup.map (residue _) k) _ (fun Z ↦ ?_) g
  rw [map_mul, GeneralLinearGroup.map_radicalHom _ _ (isIdempotentElem_diagonal_indicator_one T)
    (by ext i j; by_cases hi : i ∈ T <;> simp [diagonal_apply, hi, apply_ite]), toAdd_ofAdd, hs]

end TauCeti
