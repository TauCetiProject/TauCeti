/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.FlexiblePrice
public import TauCeti.LinearAlgebra.CoordTensor.Flattening.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Arch
import TauCeti.Analysis.AbsoluteValue.LinearForms
import TauCeti.NumberTheory.Height.House

/-!
# The archimedean obstruction and the height inequality

Let `K` be a number field, `X` a set of sites and `H` a function of the tensors over `K` placed
at the sites of `X`, for instance a flexible price for the trivial absolute value of `K`
(`TauCeti.IsFlexiblePrice`). A tensor on a finite set `S ⊆ X` of sites is a coordinate tensor
`T : CoordTensor K S`, and its `k`-th power is the Kronecker power `npowRec k T`. At an infinite
place `w`, `‖·‖_w` is the Euclidean norm `NumberField.InfinitePlace.archNorm`, and
`arch T = ∑_w n_w log₂ ‖T‖_w` is `TauCeti.arch`; at a finite place `v`, `|·|_v` is the
degree-normalized absolute value `TauCeti.GlobalNumberFields.normAbs`. These two predicates limit
how closely the powers of a tensor `T` can be approximated by cheaper tensors, that is tensors `Z`
with `H(Z) ≤ k (H(T) - γ)` for a fixed rate `γ > 0`:

* `TauCeti.HasArchObstruction H S T α γ`: it is not the case that every power `T^⊗k` is `E + Z`
  with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and `H(Z) ≤ k (H(T) - γ)`. So the
  obstruction holds as soon as one power has no such decomposition.
* `TauCeti.HeightInequality H S T c`: for every finite set `s` of finite places, all reals `β_v`
  and every `δ > 0`, if for infinitely many `k` and every `v ∈ s` some `Z_v` has
  `H(Z_v) ≤ k (H(T) - δ)` and `|(T^⊗k - Z_v)_x|_v ≤ 2^(k β_v)` at every entry `x`, then
  `∑_(v ∈ s) β_v + arch T ≥ c`. The height inequality proper is the bound `c = 0`.

For a flexible price `H` for the trivial absolute value, every nonzero tensor has `H ≥ 0`
(`TauCeti.IsFlexiblePrice.nonneg_of_trivial`). So at a tensor `T` with `H(T) = 0` the only cheaper
tensor is `0`, and both predicates reduce to the arithmetic of the entries of `T`. At a nonzero
tensor `T` with entries in the ring of integers and `H(T) = 0`:

* no power `T^⊗k` with `k ≥ 1` is within `2^(-α k)` of a cheaper tensor at every infinite place,
  for any rates `α, γ > 0`, because a nonzero algebraic integer is not small at every infinite
  place (`TauCeti.IsFlexiblePrice.not_exists_coeff_npowRec_eq_add_of_trivial_of_apply_eq_zero`); in
  particular `H` has the archimedean obstruction at `T` at all rates `α, γ > 0`;
* `H` satisfies the height inequality at `T`, because the logarithmic Euclidean height of `T`,
  which is nonnegative, is at most `arch T` plus the local terms `log₂ max_x |T_x|_v` at the places
  `v` of any finite set of finite places (`TauCeti.logb_height2_le_arch_add_sum`).

A flexible price for the trivial absolute value vanishes on nonzero tensors with all legs at one
site (`TauCeti.IsFlexiblePrice.apply_eq_zero_of_trivial_of_subsingleton`), which gives the case of
one site: there `H` has the archimedean obstruction at all rates `α, γ > 0` and satisfies the
height inequality at every nonzero integral tensor.

The results on the archimedean obstruction do not use that `K` is finite over `ℚ`, and are stated
for every algebraic extension `K` of `ℚ`.

## Main definitions

* `TauCeti.HasArchObstruction`: the archimedean obstruction at a tensor at rates `(α, γ)`.
* `TauCeti.HeightInequality`: the height inequality at a tensor with a bound `c`.

## Main results

* `TauCeti.CoordTensor.archNorm_coeff_mul`, `TauCeti.CoordTensor.archNorm_coeff_npowRec`: the
  Euclidean norm at an infinite place is multiplicative under the Kronecker product.
* `TauCeti.CoordTensor.archNorm_submatrix_flattening_le`: a submatrix of a flattening, selected
  by injective row and column maps, has at most the Euclidean norm of the tensor.
* `TauCeti.hasArchObstruction_iff`: the obstruction holds exactly when some power has no
  decomposition.
* `TauCeti.HasArchObstruction.mono`: the obstruction at rates `(α, γ)` gives it at all larger rates.
* `TauCeti.heightInequality_iff`: the height inequality, unfolded.
* `TauCeti.HeightInequality.mono`: a height inequality with a bound `c` gives every smaller bound.
* `TauCeti.HeightInequality.pad`: the height inequality passes to a tensor padded with sites of
  dimension `1`.
* `TauCeti.IsFlexiblePrice.heightInequality_of_trivial_of_coeff_eq_kroneckerPi_mulVec`: the height
  inequality passes from a tensor `U` to a tensor `T` contracting to it by integral matrices, when
  `U` has the same price and at most the archimedean size of `T`.
* `TauCeti.IsFlexiblePrice.not_exists_coeff_npowRec_eq_add_of_trivial_of_apply_eq_zero`: at an
  integral tensor of price `0`, no power `T^⊗k` with `k ≥ 1` is `E + Z` with `E` small at every
  infinite place and `Z` cheaper.
* `TauCeti.IsFlexiblePrice.hasArchObstruction_of_trivial_of_apply_eq_zero`,
  `TauCeti.IsFlexiblePrice.heightInequality_of_trivial_of_apply_eq_zero`: the archimedean
  obstruction and the height inequality at an integral tensor of price `0`.
* `TauCeti.IsFlexiblePrice.hasArchObstruction_of_trivial_of_subsingleton`,
  `TauCeti.IsFlexiblePrice.heightInequality_of_trivial_of_subsingleton`: the case of a nonzero
  integral tensor with all legs at one site.
-/

public section

namespace TauCeti

open CoordTensor NumberField Filter Real
open IsDedekindDomain (HeightOneSpectrum)
open GlobalNumberFields (normAbs normAbs_pos normAbs_inl_le_one_of_isIntegral
  normalizedAbsValue_inl normAbs_pow_finrank)
open scoped Matrix

variable {K X : Type*} [Field K] [DecidableEq X]

section ArchNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Euclidean norm at an infinite place `w` of the coordinates of a Kronecker product is the
product of those of the factors. -/
@[simp]
theorem CoordTensor.archNorm_coeff_mul (w : InfinitePlace K) (s t : CoordTensor K ι) :
    w.archNorm (s * t).coeff = w.archNorm s.coeff * w.archNorm t.coeff := by
  have h := sum_map_coeff_mul ((powMonoidHom 2).comp (w : K →* ℝ)) s t
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, powMonoidHom_apply] at h
  rw [InfinitePlace.archNorm_def, h, sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← InfinitePlace.archNorm_def, ← InfinitePlace.archNorm_def]

/-- The Euclidean norm at an infinite place `w` of the coordinates of the Kronecker power
`npowRec k t` is the `k`-th power of that of `t`. -/
@[simp]
theorem CoordTensor.archNorm_coeff_npowRec (w : InfinitePlace K) (t : CoordTensor K ι) (k : ℕ) :
    w.archNorm (npowRec k t).coeff = w.archNorm t.coeff ^ k := by
  have h := sum_map_coeff_npowRec ((powMonoidHom 2).comp (w : K →* ℝ)) t k
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, powMonoidHom_apply] at h
  -- `√(S ^ k) = √S ^ k` for the sum of squares `S ≥ 0`.
  rw [InfinitePlace.archNorm_def, InfinitePlace.archNorm_def, h,
    sqrt_eq_iff_eq_sq (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
      (pow_nonneg (sqrt_nonneg _) _),
    pow_right_comm, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- The Euclidean norm at an infinite place `w` of the entries of a submatrix of a flattening of a
tensor `U`, selected by injective maps of rows and columns, is at most that of the coordinates of
`U`. -/
theorem CoordTensor.archNorm_submatrix_flattening_le (w : InfinitePlace K) (U : CoordTensor K ι)
    (S : Finset ι) {κ κ' : Type*} [Fintype κ] [Fintype κ']
    {ρ : κ → ∀ p : {p // p ∈ S}, Fin (U.dim p)} {γ : κ' → ∀ p : {p // p ∉ S}, Fin (U.dim p)}
    (hρ : Function.Injective ρ) (hγ : Function.Injective γ) :
    w.archNorm (fun p : κ × κ' => (U.flattening S).submatrix ρ γ p.1 p.2) ≤
      w.archNorm U.coeff := by
  -- The entries are the coordinates of `U` at the combined indices.
  set e := fun p : κ × κ' =>
    (Equiv.piEquivPiSubtypeProd (· ∈ S) fun p => Fin (U.dim p)).symm (ρ p.1, γ p.2)
  have he : Function.Injective e := fun p q h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((Equiv.injective _) h)
    exact Prod.ext (hρ h₁) (hγ h₂)
  have hU : (fun p : κ × κ' => (U.flattening S).submatrix ρ γ p.1 p.2) = U.coeff ∘ e := by
    funext p
    simp [e, flattening_apply]
  rw [hU]
  exact InfinitePlace.archNorm_comp_le w he U.coeff

end ArchNorm

section Predicates

/-- `H` has the archimedean obstruction at the tensor `T` at rates `(α, γ)` when it is not the
case that every power `T^⊗k` is `E + Z` with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and
`H(Z) ≤ k (H(T) - γ)`. So it holds as soon as one power `T^⊗k` has no such decomposition. -/
def HasArchObstruction (H : (S : Finset X) → CoordTensor K S → WithBot ℝ) (S : Finset X)
    (T : CoordTensor K S) (α γ : ℝ) : Prop :=
  ¬ ∀ k : ℕ, ∃ E Z : (∀ s, Fin ((npowRec k T).dim s)) → K,
    (npowRec k T).coeff = E + Z ∧ (∀ w : InfinitePlace K, w.archNorm E ≤ (2 : ℝ) ^ (-(α * k))) ∧
      H S ⟨_, Z⟩ + ((k * γ : ℝ) : WithBot ℝ) ≤ k • H S T

/-- The archimedean obstruction at rates `(α, γ)` holds exactly when some power `T^⊗k` is not
`E + Z` with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and `H(Z) ≤ k (H(T) - γ)`. -/
theorem hasArchObstruction_iff {H : (S : Finset X) → CoordTensor K S → WithBot ℝ}
    {S : Finset X} {T : CoordTensor K S} {α γ : ℝ} :
    HasArchObstruction H S T α γ ↔
      ∃ k : ℕ, ¬ ∃ E Z : (∀ s, Fin ((npowRec k T).dim s)) → K,
        (npowRec k T).coeff = E + Z ∧
          (∀ w : InfinitePlace K, w.archNorm E ≤ (2 : ℝ) ^ (-(α * k))) ∧
          H S ⟨_, Z⟩ + ((k * γ : ℝ) : WithBot ℝ) ≤ k • H S T :=
  not_forall

/-- The archimedean obstruction at rates `(α, γ)` gives the archimedean obstruction at all larger
rates. -/
theorem HasArchObstruction.mono {H : (S : Finset X) → CoordTensor K S → WithBot ℝ} {S : Finset X}
    {T : CoordTensor K S} {α α' γ γ' : ℝ} (h : HasArchObstruction H S T α γ) (hα : α ≤ α')
    (hγ : γ ≤ γ') : HasArchObstruction H S T α' γ' := by
  obtain ⟨k, hk⟩ := hasArchObstruction_iff.mp h
  refine hasArchObstruction_iff.mpr ⟨k, fun ⟨E, Z, hEZ, hE, hZ⟩ => hk ⟨E, Z, hEZ, fun w => ?_, ?_⟩⟩
  · exact (hE w).trans (rpow_le_rpow_of_exponent_le one_le_two (by gcongr))
  · exact (add_le_add le_rfl (WithBot.coe_le_coe.mpr (by gcongr))).trans hZ

variable [NumberField K]

/-- `H` satisfies the height inequality at the tensor `T` with the bound `c` when, for every
finite set `s` of finite places, all reals `β_v` and every `δ > 0`, the following holds: if for
infinitely many `k` and every `v ∈ s` some `Z_v` has `H(Z_v) ≤ k (H(T) - δ)` and
`|(T^⊗k - Z_v)_x|_v ≤ 2^(k β_v)` at every entry `x`, then `∑_(v ∈ s) β_v + arch T ≥ c`. Here
`|·|_v` is the degree-normalized absolute value `TauCeti.GlobalNumberFields.normAbs`. The height
inequality proper is the bound `c = 0`. -/
def HeightInequality (H : (S : Finset X) → CoordTensor K S → WithBot ℝ) (S : Finset X)
    (T : CoordTensor K S) (c : ℝ) : Prop :=
  ∀ (s : Finset (HeightOneSpectrum (𝓞 K))) (β : HeightOneSpectrum (𝓞 K) → ℝ) (δ : ℝ), 0 < δ →
    (∃ᶠ k in atTop, ∀ v ∈ s, ∃ Z : (∀ s, Fin ((npowRec k T).dim s)) → K,
      H S ⟨_, Z⟩ + ((k * δ : ℝ) : WithBot ℝ) ≤ k • H S T ∧
        ∀ x, normAbs (.inl v) ((npowRec k T).coeff x - Z x) ≤ (2 : ℝ) ^ (k * β v)) →
    c ≤ ∑ v ∈ s, β v + arch T.coeff

/-- The height inequality with the bound `c`, unfolded. -/
theorem heightInequality_iff {H : (S : Finset X) → CoordTensor K S → WithBot ℝ} {S : Finset X}
    {T : CoordTensor K S} {c : ℝ} :
    HeightInequality H S T c ↔
      ∀ (s : Finset (HeightOneSpectrum (𝓞 K))) (β : HeightOneSpectrum (𝓞 K) → ℝ) (δ : ℝ), 0 < δ →
        (∃ᶠ k in atTop, ∀ v ∈ s, ∃ Z : (∀ s, Fin ((npowRec k T).dim s)) → K,
          H S ⟨_, Z⟩ + ((k * δ : ℝ) : WithBot ℝ) ≤ k • H S T ∧
            ∀ x, normAbs (.inl v) ((npowRec k T).coeff x - Z x) ≤ (2 : ℝ) ^ (k * β v)) →
        c ≤ ∑ v ∈ s, β v + arch T.coeff :=
  Iff.rfl

/-- A height inequality with the bound `c` gives the height inequality with every bound
`c' ≤ c`. -/
theorem HeightInequality.mono {H : (S : Finset X) → CoordTensor K S → WithBot ℝ} {S : Finset X}
    {T : CoordTensor K S} {c c' : ℝ} (h : HeightInequality H S T c) (hc : c' ≤ c) :
    HeightInequality H S T c' :=
  heightInequality_iff.mpr fun s β δ hδ hk => hc.trans (heightInequality_iff.mp h s β δ hδ hk)

/-- **The height inequality passes to a padded tensor.** Padding a tensor with sites of dimension
`1` changes neither the powers, through `TauCeti.CoordTensor.padEquiv`, nor the archimedean size,
so the height inequality at `T` on `S` gives the height inequality at `pad h T` on `S' ⊇ S`. The
only property of `H` used is its invariance under padding, which is one of the laws of a flexible
price (`TauCeti.IsFlexiblePrice.map_pad`). -/
theorem HeightInequality.pad {H : (S : Finset X) → CoordTensor K S → WithBot ℝ}
    (hpad : ∀ {S S' : Finset X} (h : S ⊆ S') (T : CoordTensor K S),
      H S' (CoordTensor.pad h T) = H S T)
    {S S' : Finset X} (h : S ⊆ S') {T : CoordTensor K S} {c : ℝ}
    (hT : HeightInequality H S T c) : HeightInequality H S' (CoordTensor.pad h T) c := by
  intro s β δ hδ hfreq
  have hcoeff : (CoordTensor.pad h T).coeff = T.coeff ∘ padEquiv h T := funext fun _ => coeff_pad ..
  rw [hcoeff, arch_comp_equiv]
  refine hT s β δ hδ (hfreq.mono fun k hk v hv => ?_)
  obtain ⟨Z, hZ, hZx⟩ := hk v hv
  -- Read `Z` on the index tuples of `npowRec k T` through `npowRecPadEquiv`.
  set e := npowRecPadEquiv h T k with he
  -- `Z`, read on the index tuples of `pad h (npowRec k T)`, is a padded tensor on `S`.
  set Z₀ : (∀ s, Fin ((CoordTensor.pad h (npowRec k T)).dim s)) → K := fun y =>
    Z fun s => Fin.cast (congrFun (congrArg CoordTensor.dim (npowRec_pad h T k)) s).symm (y s)
  have hcomp : Z ∘ e.symm = Z₀ ∘ (padEquiv h (npowRec k T)).symm :=
    funext fun y => congrArg Z (funext fun s => npowRecPadEquiv_symm_apply h T k y s)
  have hten : CoordTensor.pad h ⟨(npowRec k T).dim, Z ∘ e.symm⟩ =
      ⟨(npowRec k (CoordTensor.pad h T)).dim, Z⟩ := by
    refine Eq.trans ?_ (CoordTensor.ext (congrArg CoordTensor.dim (npowRec_pad h T k)).symm
      fun x => congrArg Z (funext fun s => Fin.ext rfl) :
      (⟨_, Z₀⟩ : CoordTensor K S') = ⟨(npowRec k (CoordTensor.pad h T)).dim, Z⟩)
    rw [hcomp]
    exact pad_mk_comp_padEquiv_symm h (npowRec k T) Z₀
  refine ⟨Z ∘ e.symm, ?_, fun x => ?_⟩
  · calc H S ⟨_, Z ∘ e.symm⟩ + ((k * δ : ℝ) : WithBot ℝ)
        = H S' ⟨_, Z⟩ + ((k * δ : ℝ) : WithBot ℝ) := by rw [← hpad h, hten]
      _ ≤ k • H S' (CoordTensor.pad h T) := hZ
      _ = k • H S T := by rw [hpad]
  · rw [show (npowRec k T).coeff x = (npowRec k (CoordTensor.pad h T)).coeff (e.symm x) by
      rw [coeff_npowRec_pad, he, Equiv.apply_symm_apply]]
    exact hZx _

end Predicates

namespace IsFlexiblePrice

variable [DecidableEq K] {H : (S : Finset X) → CoordTensor K S → WithBot ℝ}
  {S : Finset X} {T : CoordTensor K S}

section ArchObstruction

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Let `H` be a flexible price for the trivial absolute value of an algebraic extension of `ℚ` and
`T` a tensor with entries in the ring of integers and `H(T) = 0`. For rates `α, γ > 0` and `k ≥ 1`,
the power `T^⊗k` is not `E + Z` with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and
`H(Z) ≤ k (H(T) - γ)`. -/
theorem not_exists_coeff_npowRec_eq_add_of_trivial_of_apply_eq_zero
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H)
    (hTi : ∀ x, IsIntegral ℤ (T.coeff x)) (hHT : H S T = 0) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ E Z : (∀ s, Fin ((npowRec k T).dim s)) → K,
      (npowRec k T).coeff = E + Z ∧
        (∀ w : InfinitePlace K, w.archNorm E ≤ (2 : ℝ) ^ (-(α * k))) ∧
        H S ⟨_, Z⟩ + ((k * γ : ℝ) : WithBot ℝ) ≤ k • H S T := by
  rintro ⟨E, Z, hEZ, hE, hZ⟩
  have hZ0 : Z = 0 := hH.coeff_eq_zero_of_trivial_of_add_le_nsmul hHT (by positivity) hZ
  rw [hZ0, add_zero] at hEZ
  have hT : T.coeff ≠ 0 := fun h => by simp [(hH.eq_bot_iff S T).mpr h] at hHT
  obtain ⟨x, hx : T.coeff x ≠ 0⟩ := Function.ne_iff.mp hT
  obtain ⟨y, hy⟩ := exists_coeff_npowRec_eq_pow T k x
  -- At some infinite place `w`, the entry `E_y = T_x ^ k` has `|E_y|_w ≥ 1 > 2^(-α k)`.
  obtain ⟨σ, hσ⟩ := exists_ringHom_one_le_norm (hTi x) hx
  have h1 : 1 ≤ InfinitePlace.mk σ (E y) := by
    rw [← hEZ, hy, map_pow, InfinitePlace.apply]
    exact one_le_pow₀ hσ
  have h2 : (2 : ℝ) ^ (-(α * k)) < 1 :=
    rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (by positivity))
  exact h2.not_ge (h1.trans ((InfinitePlace.apply_le_archNorm _ E y).trans (hE _)))

/-- A flexible price `H` for the trivial absolute value of an algebraic extension of `ℚ` has the
archimedean obstruction at rates `α, γ > 0` at every tensor `T` with entries in the ring of
integers and `H(T) = 0`. -/
theorem hasArchObstruction_of_trivial_of_apply_eq_zero
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H)
    (hTi : ∀ x, IsIntegral ℤ (T.coeff x)) (hHT : H S T = 0) {α γ : ℝ} (hα : 0 < α)
    (hγ : 0 < γ) : HasArchObstruction H S T α γ :=
  hasArchObstruction_iff.mpr
    ⟨1, hH.not_exists_coeff_npowRec_eq_add_of_trivial_of_apply_eq_zero hTi hHT hα hγ le_rfl⟩

/-- A flexible price `H` for the trivial absolute value of an algebraic extension of `ℚ` has the
archimedean obstruction at rates `α, γ > 0` at every nonzero tensor with all legs at one site and
entries in the ring of integers. -/
theorem hasArchObstruction_of_trivial_of_subsingleton
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H) [Subsingleton S]
    (hTi : ∀ x, IsIntegral ℤ (T.coeff x)) (hT : T.coeff ≠ 0) {α γ : ℝ} (hα : 0 < α)
    (hγ : 0 < γ) : HasArchObstruction H S T α γ :=
  hH.hasArchObstruction_of_trivial_of_apply_eq_zero hTi
    (hH.apply_eq_zero_of_trivial_of_subsingleton hT) hα hγ

end ArchObstruction

section HeightInequality

variable [NumberField K]

/-- **The height inequality passes along a restriction by matrices with integral entries.** Let
`U = (⊗_s A_s) · T` with matrices `A_s` whose entries are algebraic integers, and suppose that `U`
is no cheaper than `T` and that the archimedean size of `U` is at most that of `T`. Then the
height inequality with the bound `c` at `U` gives it at `T`: the powers of the
restriction send a cheap approximation `Z` of `T^⊗k` to one of `U^⊗k`, no dearer because `H` does
not increase under restrictions, and no further at a finite place because the entries of the
matrices are integral and `|·|_v` is nonarchimedean. -/
theorem heightInequality_of_trivial_of_coeff_eq_kroneckerPi_mulVec
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H) {U : CoordTensor K S}
    {A : ∀ p, Matrix (Fin (U.dim p)) (Fin (T.dim p)) K} (hA : ∀ p i j, IsIntegral ℤ (A p i j))
    (hUT : U.coeff = Matrix.kroneckerPi A *ᵥ T.coeff) (hHUT : H S T ≤ H S U)
    (harch : arch U.coeff ≤ arch T.coeff) {c : ℝ} (hU : HeightInequality H S U c) :
    HeightInequality H S T c := by
  intro s β δ hδ hfreq
  refine (hU s β δ hδ (hfreq.mono fun k hk v hv => ?_)).trans (by linarith)
  obtain ⟨Z, hZ, hZx⟩ := hk v hv
  -- The `k`-th Kronecker power of the restriction, again with entries in the ring of integers.
  obtain ⟨B, hB, hBUT⟩ := CoordTensor.exists_coeff_npowRec_eq_kroneckerPi_mulVec_of_mem
    (O := integralClosure ℤ K) (fun p i j => (mem_integralClosure_iff ℤ K).2 (hA p i j)) hUT k
  have hBi (x y) : IsIntegral ℤ (Matrix.kroneckerPi B x y) :=
    (mem_integralClosure_iff ℤ K).1 (by
      rw [Matrix.kroneckerPi_apply]
      exact Subalgebra.prod_mem _ fun p _ => hB p _ _)
  refine ⟨Matrix.kroneckerPi B *ᵥ Z, ?_, fun x => ?_⟩
  · have hmono : H S ⟨(npowRec k U).dim, Matrix.kroneckerPi B *ᵥ Z⟩ ≤
        H S ⟨(npowRec k T).dim, Z⟩ := hH.mono_of_trivial (restrictLE_iff.2 ⟨B, rfl⟩)
    exact (add_le_add hmono le_rfl).trans (hZ.trans (nsmul_le_nsmul_right hHUT k))
  · -- At `v` the entries of `B` have absolute value at most `1`, and `|·|_v` is nonarchimedean.
    have hdiff : (npowRec k U).coeff x - (Matrix.kroneckerPi B *ᵥ Z) x =
        Matrix.kroneckerPi B x ⬝ᵥ ((npowRec k T).coeff - Z) := by
      rw [hBUT, ← Pi.sub_apply, ← Matrix.mulVec_sub]
      rfl
    have hna := HeightOneSpectrum.isNonarchimedean_adicAbv K v
    have hpow {y : K} {t : ℝ} (hy : normAbs (.inl v) y ≤ t) :
        HeightOneSpectrum.adicAbv K v y ≤ t ^ Module.finrank ℚ K := by
      rw [← normalizedAbsValue_inl, ← normAbs_pow_finrank]
      exact pow_le_pow_left₀ (GlobalNumberFields.normAbs_nonneg _ _) hy _
    have hdot := (HeightOneSpectrum.adicAbv K v).apply_dotProduct_le_mul_of_isNonarchimedean hna
      zero_le_one (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (k * β v)) ^ Module.finrank ℚ K)
      (y := Matrix.kroneckerPi B x) (x := (npowRec k T).coeff - Z)
      (fun j => (hpow (normAbs_inl_le_one_of_isIntegral v (hBi x j))).trans_eq (one_pow _))
      fun j => hpow (by rw [Pi.sub_apply]; exact hZx j)
    rw [hdiff]
    refine (pow_le_pow_iff_left₀ (GlobalNumberFields.normAbs_nonneg _ _) (by positivity)
      (Module.finrank_pos (R := ℚ) (M := K)).ne').1 ?_
    rw [normAbs_pow_finrank, normalizedAbsValue_inl]
    exact hdot.trans_eq (one_mul _)

/-- A flexible price `H` for the trivial absolute value of a number field satisfies the height
inequality at every tensor `T` with entries in the ring of integers and `H(T) = 0`. -/
theorem heightInequality_of_trivial_of_apply_eq_zero
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H)
    (hTi : ∀ x, IsIntegral ℤ (T.coeff x)) (hHT : H S T = 0) : HeightInequality H S T 0 := by
  rw [heightInequality_iff]
  intro s β δ hδ h
  obtain ⟨k, hks, hk⟩ := (h.and_eventually (eventually_ge_atTop 1)).exists
  have hT : T.coeff ≠ 0 := fun h => by simp [(hH.eq_bot_iff S T).mpr h] at hHT
  obtain ⟨x₀, hx₀ : T.coeff x₀ ≠ 0⟩ := Function.ne_iff.mp hT
  have : Nonempty (∀ p, Fin (T.dim p)) := ⟨x₀⟩
  have hβ (v) (hv : v ∈ s) : logb 2 (⨆ x, normAbs (.inl v) (T.coeff x)) ≤ β v := by
    obtain ⟨Z, hZ, hZx⟩ := hks v hv
    have hZ0 : Z = 0 := hH.coeff_eq_zero_of_trivial_of_add_le_nsmul hHT (by positivity) hZ
    have hpos : 0 < ⨆ x, normAbs (.inl v) (T.coeff x) := (normAbs_pos _ hx₀).trans_le
      (le_ciSup (f := fun x => normAbs (.inl v) (T.coeff x)) (Set.finite_range _).bddAbove x₀)
    rw [logb_le_iff_le_rpow one_lt_two hpos]
    refine ciSup_le fun x => le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) ?_
    obtain ⟨y, hy⟩ := exists_coeff_npowRec_eq_pow T k x
    rw [← map_pow, ← hy, ← rpow_mul_natCast zero_le_two, mul_comm (β v)]
    simpa only [hZ0, Pi.zero_apply, sub_zero] using hZx y
  have h0 := logb_nonneg one_lt_two (one_le_height2_of_ne_zero hT)
  have h1 := logb_height2_le_arch_add_sum (S := s) fun v _ x =>
    normAbs_inl_le_one_of_isIntegral v (hTi x)
  linarith [Finset.sum_le_sum hβ]

/-- A flexible price `H` for the trivial absolute value of a number field satisfies the height
inequality at every nonzero tensor with all legs at one site and entries in the ring of
integers. -/
theorem heightInequality_of_trivial_of_subsingleton
    (hH : IsFlexiblePrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) H) [Subsingleton S]
    (hTi : ∀ x, IsIntegral ℤ (T.coeff x)) (hT : T.coeff ≠ 0) : HeightInequality H S T 0 :=
  hH.heightInequality_of_trivial_of_apply_eq_zero hTi
    (hH.apply_eq_zero_of_trivial_of_subsingleton hT)

end HeightInequality

end IsFlexiblePrice

end TauCeti
