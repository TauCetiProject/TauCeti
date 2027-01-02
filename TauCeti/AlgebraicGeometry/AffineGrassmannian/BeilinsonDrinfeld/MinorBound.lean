/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.PoleBound
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.MinorBound
public import TauCeti.Algebra.Order.BigOperators.Dominance
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation

/-!
# Beilinson–Drinfeld Grassmannians bounded by coweights

Let `f : X ⟶ B` be separated and smooth of relative dimension one. A `T`-point of the
Beilinson–Drinfeld Grassmannian of `GL_n` consists of legs `(x_i)_{i ∈ I}` and a chain of
modifications `φ_j` of vector bundles of rank `n` on `T ×_B X` along the graphs `Γ_{x_i}`. Let
`ω_i = (ω_{i,1} ≥ ⋯ ≥ ω_{i,n})` be a dominant coweight of `GL_n` for each leg. This file defines the
subfunctor of points at which, for every `r`, the exterior power `⋀ʳ φ_j` has poles bounded by the
divisor `∑ (ω_{i,1} + ⋯ + ω_{i,r}) Γ_{x_i}` over the legs in the `j`-th block, and for `r = n`
the inverse of `⋀ⁿ φ_j` has poles bounded by the opposite divisor. So for one block consisting of
one leg `x`, the modification `E ⤳ 𝒪ⁿ` satisfies `⋀ʳ E ⊆ (⋀ʳ 𝒪ⁿ)((ω_1 + ⋯ + ω_r) Γ_x)`, with
equality for `r = n`. For a modification over a field these are the inequalities saying that its
relative position at `x` is at most `ω` in the dominance order.

In the dominance order `ω ≤ ω'` means that the partial sums of `ω` are at most those of `ω'`, with
equal totals. This is `TauCeti.Dominates ω ω'`, in which the smaller coweight comes first.

The coefficients of the divisors may be negative, and then the bounds require zeros. The definition
makes sense for all integral vectors `ω_i`, but it has this meaning only for dominant ones. It uses
the exterior powers of the standard representation and the inverse of the determinant. The points
are not required to lie in the closure of a Schubert cell, and no comparison with such a closure is
made here: over nonreduced bases these conditions could be weaker.

## Main declarations

* `TauCeti.AlgebraicGeometry.BDGrassmannian.Point.IsMinorBounded`: points bounded by coweights;
* `TauCeti.AlgebraicGeometry.bdGrassmannianMinorBounded`: the subfunctor of these points;
* `TauCeti.AlgebraicGeometry.bdGrassmannianMinorBounded_mono`: it grows with the coweights in the
  dominance order;
* `TauCeti.AlgebraicGeometry.bdGrassmannianMinorBounded_zero`: for the coweights `0` it is the unit
  section;
* `TauCeti.AlgebraicGeometry.bdGrassmannianMinorBounded_preimage_bdGrassmannianReindex`: coweights
  add up along diagonals;
* `TauCeti.AlgebraicGeometry.BDGrassmannian.Point.IsMinorBounded.exists_forall_map_iff`,
  `TauCeti.AlgebraicGeometry.BDGrassmannian.Point.exists_forall_isMinorBounded_map_iff`: being
  bounded by coweights is a closed condition on the base `T`, for points bounded by some other
  coweights, and for all points if `T ×_B X` is quasi-compact.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 1.
* Y. Varshavsky, *Moduli spaces of principal F-bundles*, Selecta Math. 10 (2004), Section 2.
* M. Finkelberg, I. Mirković, *Semi-infinite flags I. Case of global curve `ℙ¹`*, Sections 10.2 and
  10.3.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe w w' u

noncomputable section

variable {B X : Scheme.{u}} {f : X ⟶ B} {I : Type w} [Fintype I] {J : Type w'} [Fintype J]
  {k : ℕ} {p : I → Fin k} {n : ℕ} {T T' : Over B} {ω ω' : I → Fin n → ℤ}

section Ideal

/-- For legs `(x_i)` and integral vectors `ω_i = (ω_{i,1}, …, ω_{i,n})`, the ideal sheaf of the
divisor `∑ max(ω_{i,1} + ⋯ + ω_{i,r}, 0) Γ_{x_i}` on `T ×_B X`, the sum being over the legs in the
`j`-th block. For `ω` and `-ω` one obtains two effective divisors whose difference is
`∑ (ω_{i,1} + ⋯ + ω_{i,r}) Γ_{x_i}`. They are its positive and negative parts only formally, leg by
leg: when legs collide, they can have common components. -/
def minorLegsIdeal (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) (ω : I → Fin n → ℤ) (r : ℕ)
    (j : Fin k) : (pullback T.hom f).IdealSheafData :=
  legsIdeal p x (fun i ↦ (prefixSum r (ω i)).toNat) j

/-- The ideal sheaf `minorLegsIdeal p x ω r` is the ideal of the legs for the positive parts of the
partial sums of `ω`. -/
lemma minorLegsIdeal_def (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) (ω : I → Fin n → ℤ) (r : ℕ)
    (j : Fin k) :
    minorLegsIdeal p x ω r j = legsIdeal p x (fun i ↦ (prefixSum r (ω i)).toNat) j := (rfl)

/-- For `-ω`, one obtains the ideal of the legs for the negative parts of the partial sums of
`ω`. -/
lemma minorLegsIdeal_neg (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) (ω : I → Fin n → ℤ) (r : ℕ)
    (j : Fin k) :
    minorLegsIdeal p x (-ω) r j = legsIdeal p x (fun i ↦ (-prefixSum r (ω i)).toNat) j := by
  simp [minorLegsIdeal_def, prefixSum_def]

/-- For the vectors `0`, the ideals bounding the minors are the unit ideals. -/
@[simp]
lemma minorLegsIdeal_zero (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) :
    minorLegsIdeal p x (0 : I → Fin n → ℤ) = ⊤ := by
  ext1 r
  ext1 j
  simp only [minorLegsIdeal_def, Pi.zero_apply, prefixSum_zero_right, Int.toNat_zero]
  exact congrFun (legsIdeal_zero p x) j

/-- The ideals bounding the minors decrease in the partial sums of the vectors `ω_i`. -/
lemma minorLegsIdeal_anti (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) {r : ℕ}
    (h : ∀ i, prefixSum r (ω i) ≤ prefixSum r (ω' i)) :
    minorLegsIdeal p x ω' r ≤ minorLegsIdeal p x ω r :=
  legsIdeal_antitone p x fun i ↦ Int.toNat_le_toNat (h i)

/-- If `f` is separated, the ideals bounding the minors commute with base change in `T`. -/
lemma minorLegsIdeal_comp [IsSeparated f] (p : I → Fin k) (φ : T' ⟶ T) (x : I → (T ⟶ Over.mk f))
    (ω : I → Fin n → ℤ) : minorLegsIdeal p (fun i ↦ φ ≫ x i) ω =
      fun r j ↦ (minorLegsIdeal p x ω r j).comap (baseChangeMap f φ) := by
  ext1 r
  exact funext (legsIdeal_comp p φ x _)

variable [IsSeparated f] [SmoothOfRelativeDimension 1 f]

/-- The ideals bounding the minors are ideal sheaves of relative effective Cartier divisors. -/
lemma isRelativeEffectiveCartier_minorLegsIdeal (p : I → Fin k) (x : I → (T ⟶ Over.mk f))
    (ω : I → Fin n → ℤ) (r : ℕ) (j : Fin k) :
    (minorLegsIdeal p x ω r j).IsRelativeEffectiveCartier (pullback.fst T.hom f) :=
  isRelativeEffectiveCartier_legsIdeal p x _ j

/-- **Only the partial sums matter.** Let `a_{r, i}` and `b_{r, i}` be multiplicities with
`a_{r, i} - b_{r, i} = ω_{i,1} + ⋯ + ω_{i,r}`. Then a chain satisfies the bounds on the minors given
by `ω` if and only if it satisfies those given by the ideals of the legs with multiplicities
`a_{r, i}` and `b_{r, i}`. -/
theorem ModificationChain.isMinorBounded_minorLegsIdeal_iff_of_sub_eq {x : I → (T ⟶ Over.mk f)}
    {a b : ℕ → I → ℕ} (h : ∀ r i, (a r i : ℤ) - b r i = prefixSum r (ω i))
    {C : ModificationChain n (legsCompl p x)} :
    isMinorBounded (minorLegsIdeal p x ω) (minorLegsIdeal p x (-ω)) C ↔
      isMinorBounded (fun r ↦ legsIdeal p x (a r)) (fun r ↦ legsIdeal p x (b r)) C := by
  refine isMinorBounded_iff_of_mul_eq
    (fun r j ↦ (isRelativeEffectiveCartier_minorLegsIdeal p x (-ω) r j).isEffectiveCartier)
    (fun _ j ↦ (isRelativeEffectiveCartier_legsIdeal p x _ j).isEffectiveCartier) fun r j ↦ ?_
  rw [minorLegsIdeal_neg, minorLegsIdeal_def, ← legsIdeal_add, ← legsIdeal_add]
  congr 1
  ext i
  have hi := h r i
  simp only [Pi.add_apply]
  omega

end Ideal

namespace BDGrassmannian

/-- A point of the Beilinson–Drinfeld Grassmannian of `GL_n` with legs `(x_i)` **has minors bounded
by the coweights `ω_i`** if for all `r` and `j` the `r`-th exterior power of its `j`-th modification
has poles bounded by the divisor `∑ (ω_{i,1} + ⋯ + ω_{i,r}) Γ_{x_i}` and the `n`-th exterior power
of the inverse of this modification by the divisor `-∑ (ω_{i,1} + ⋯ + ω_{i,n}) Γ_{x_i}`, all sums
being over the `i` with `p i = j`. -/
def Point.IsMinorBounded (ω : I → Fin n → ℤ) (c : Point f p n T) : Prop :=
  c.lift (fun x C ↦ ModificationChain.isMinorBounded (minorLegsIdeal p x ω)
    (minorLegsIdeal p x (-ω)) C.toModificationChain) fun _ _ _ ⟨e⟩ ↦ propext <|
      (ModificationChain.isMinorBounded _ _).prop_iff_of_iso
        ((FramedModificationChain.forget n _).mapIso e)

/-- The point given by legs `x` and a framed chain has minors bounded by `ω` if and only if the
chain has minors bounded by the corresponding ideals of the legs. -/
@[simp]
lemma Point.isMinorBounded_mk {x : I → (T ⟶ Over.mk f)}
    {C : FramedModificationChain n (legsCompl p x)} : (Point.mk x C).IsMinorBounded ω ↔
      ModificationChain.isMinorBounded (minorLegsIdeal p x ω) (minorLegsIdeal p x (-ω))
        C.toModificationChain :=
  Iff.of_eq (lift_mk _ _ x C)

/-- **Bounds on the minors are monotone in the dominance order** on the coweights: a point with
minors bounded by `ω` has minors bounded by `ω'` if `Dominates (ω i) (ω' i)` for all `i`, that is,
if the partial sums of `ω_i` are at most those of `ω'_i`, with equal totals. -/
theorem Point.IsMinorBounded.mono {c : Point f p n T} (hc : c.IsMinorBounded ω)
    (h : ∀ i, Dominates (ω i) (ω' i)) : c.IsMinorBounded ω' := by
  obtain ⟨x, C, rfl⟩ := c.exists_mk_eq
  simp only [dominates_iff_forall_prefixSum_le] at h
  have hn (i : I) : prefixSum n (ω i) = prefixSum n (ω' i) := by
    rw [prefixSum_of_le le_rfl, prefixSum_of_le le_rfl, (h i).1]
  refine isMinorBounded_mk.mpr <| ModificationChain.isMinorBounded_mono
    (fun r ↦ minorLegsIdeal_anti p x fun i ↦ (h i).2 r)
    (fun r j ↦ ?_) ?_ ?_ _ (isMinorBounded_mk.mp hc)
  · rw [minorLegsIdeal_neg, minorLegsIdeal_neg]
    exact legsIdeal_antitone p x (fun i ↦ Int.toNat_le_toNat (neg_le_neg ((h i).2 r))) j
  · ext1 j
    simp only [minorLegsIdeal_def, hn]
  · ext1 j
    simp only [minorLegsIdeal_neg, hn]

/-- The unit points have minors bounded by `ω` if `Dominates 0 (ω i)` for all `i`, that is, if the
partial sums of `ω_i` are nonnegative and its total is `0`. -/
theorem Point.isMinorBounded_unit (h : ∀ i, Dominates 0 (ω i)) (x : I → (T ⟶ Over.mk f)) :
    (Point.unit p n x).IsMinorBounded ω := by
  refine IsMinorBounded.mono (ω := 0) ?_ h
  rw [unit_eq_mk, isMinorBounded_mk, neg_zero]
  exact ModificationChain.isMinorBounded_trivial le_rfl rfl

section

variable [IsSeparated f] [SmoothOfRelativeDimension 1 f]

/-- **Coweights add up along diagonals.** The point obtained by repeating legs along `ζ : I → J` has
minors bounded by the coweights `ω_i` if and only if the original point has minors bounded by the
sums of the `ω_i` over the fibres of `ζ`. -/
@[simp]
theorem Point.isMinorBounded_reindex_iff [DecidableEq J] {ζ : I → J} (hζ : ζ.Surjective)
    {q : J → Fin k} (c : Point f q n T) : (c.reindex hζ).IsMinorBounded ω ↔
      c.IsMinorBounded fun l ↦ ∑ i with ζ i = l, ω i := by
  obtain ⟨y, C, rfl⟩ := c.exists_mk_eq
  have hI : minorLegsIdeal (q ∘ ζ) (y ∘ ζ) ω =
      fun r ↦ legsIdeal q y fun l ↦ ∑ i with ζ i = l, (prefixSum r (ω i)).toNat := by
    ext1 r
    exact funext (legsIdeal_comp_index ζ q y _)
  have hI' : minorLegsIdeal (q ∘ ζ) (y ∘ ζ) (-ω) =
      fun r ↦ legsIdeal q y fun l ↦ ∑ i with ζ i = l, (-prefixSum r (ω i)).toNat := by
    ext1 r
    ext1 j
    rw [minorLegsIdeal_neg, legsIdeal_comp_index]
  rw [reindex_mk, isMinorBounded_mk, isMinorBounded_mk, hI, hI']
  refine (ModificationChain.isMinorBounded_restrict_iff_of_eq
    (legsCompl_comp_of_surjective hζ q y)).trans
      (ModificationChain.isMinorBounded_minorLegsIdeal_iff_of_sub_eq fun r l ↦ ?_).symm
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, prefixSum_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by omega

/-- Bounds on the minors are preserved by pullback of points along `φ : T' ⟶ T`. -/
theorem Point.IsMinorBounded.map {c : Point f p n T} (hc : c.IsMinorBounded ω) (φ : T' ⟶ T) :
    (c.map φ).IsMinorBounded ω := by
  obtain ⟨x, C, rfl⟩ := c.exists_mk_eq
  rw [map_mk, isMinorBounded_mk, baseChange_def]
  have (ω : I → Fin n → ℤ) (r : ℕ) (j : Fin k) :
      IsIso ((minorLegsIdeal p x ω r j).pullbackSheafHom (baseChangeMap f φ)) :=
    isIso_pullbackSheafHom_legsIdeal p φ x _ j
  rw [minorLegsIdeal_comp, minorLegsIdeal_comp]
  exact (isMinorBounded_mk.mp hc).pullback (baseChangeMap f φ) _

/-- The closed condition of `Point.exists_forall_isMinorBounded_map_iff`, for a point given by legs
and a framed chain with some bounds `∑ m_{r, i} Γ_{x_i}` on the poles of the `r`-th exterior powers
of the modifications and, for `r = n`, of their inverses. -/
private theorem exists_forall_isMinorBounded_map_mk_iff {x : I → (T ⟶ Over.mk f)}
    {C : FramedModificationChain n (legsCompl p x)} {m : ℕ → I → ℕ}
    (hm : ∀ r j, (FiniteLocallyFreeSheaf.toModuleHom (FiniteLocallyFreeSheaf.exteriorPowerOpenHom r
      (C.modification j).hom)).HasPolesBoundedBy (legsIdeal p x (m r) j))
    (hm' : ∀ j, (FiniteLocallyFreeSheaf.toModuleHom (FiniteLocallyFreeSheaf.exteriorPowerOpenHom n
      (C.modification j).inv)).HasPolesBoundedBy (legsIdeal p x (m n) j)) (ω : I → Fin n → ℤ) :
    ∃ K : T.left.IdealSheafData, ∀ ⦃T' : Over B⦄ (φ : T' ⟶ T),
      ((Point.mk x C).map φ).IsMinorBounded ω ↔ K ≤ φ.left.ker := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have hmul (ω : I → Fin n → ℤ) (r : ℕ) (j : Fin k) :
      minorLegsIdeal p x ω r j * legsIdeal p x (m r) j =
        legsIdeal p x ((fun i ↦ (prefixSum r (ω i)).toNat) + m r) j :=
    (legsIdeal_add p x _ _ j).symm
  have hle (ω : I → Fin n → ℤ) (r : ℕ) (j : Fin k) :
      minorLegsIdeal p x ω r j * legsIdeal p x (m r) j ≤ legsIdeal p x (m r) j :=
    (hmul ω r j).trans_le (legsIdeal_antitone p x (le_add_of_nonneg_left zero_le) j)
  have hC (ω : I → Fin n → ℤ) (r : ℕ) (j : Fin k) :
      (minorLegsIdeal p x ω r j * legsIdeal p x (m r) j).IsRelativeEffectiveCartier
        (pullback.fst T.hom f) := by
    rw [hmul]
    exact isRelativeEffectiveCartier_legsIdeal p x _ j
  have (ω : I → Fin n → ℤ) (r : ℕ) (j : Fin k) :
      IsFinite ((minorLegsIdeal p x ω r j * legsIdeal p x (m r) j).subschemeι ≫
        pullback.fst T.hom f) := by
    rw [hmul]
    infer_instance
  have (ω : I → Fin n → ℤ) (r : ℕ) (j : Fin k) :=
    locallyOfFinitePresentation_subschemeι_comp_of_isEffectiveCartier
      (hC ω r j).isEffectiveCartier (f := pullback.fst T.hom f)
  obtain ⟨K, hK⟩ := ModificationChain.exists_forall_isMinorBounded_pullback_iff
    (L := fun r ↦ legsIdeal p x (m r)) (hC ω n) (hC (-ω))
    (fun r j ↦ (hm r j).mono (hle ω r j)) fun j ↦ (hm' j).mono (hle (-ω) n j)
  refine ⟨K, fun T' φ ↦ ?_⟩
  rw [Point.map_mk, Point.isMinorBounded_mk, baseChange_def, minorLegsIdeal_comp,
    minorLegsIdeal_comp]
  exact hK (isPullback_baseChangeMap f φ) _

/-- **Bounds on the minors are closed conditions.** Let `c` be a point of the Beilinson–Drinfeld
Grassmannian over `T` with minors bounded by some coweights `ω'`. For all coweights `ω` there is an
ideal sheaf `K` on `T` such that the pullback of `c` along `φ : T' ⟶ T` has minors bounded by `ω` if
and only if `φ` factors through `V(K)`. -/
theorem Point.IsMinorBounded.exists_forall_map_iff {c : Point f p n T} (hc : c.IsMinorBounded ω')
    (ω : I → Fin n → ℤ) : ∃ K : T.left.IdealSheafData, ∀ ⦃T' : Over B⦄ (φ : T' ⟶ T),
      (c.map φ).IsMinorBounded ω ↔ K ≤ φ.left.ker := by
  obtain ⟨x, C, rfl⟩ := c.exists_mk_eq
  have h := ModificationChain.isMinorBounded_iff.mp (isMinorBounded_mk.mp hc)
  refine exists_forall_isMinorBounded_map_mk_iff (m := fun r i ↦ (prefixSum r (ω' i)).natAbs)
    (fun r j ↦ ((h j).1 r).hasPolesBoundedBy.mono ?_)
    (fun j ↦ (h j).2.hasPolesBoundedBy.mono ?_) ω
  · rw [minorLegsIdeal_def]
    exact legsIdeal_antitone p x (fun i ↦ by dsimp only; omega) j
  · rw [minorLegsIdeal_neg]
    exact legsIdeal_antitone p x (fun i ↦ by dsimp only; omega) j

/-- **Bounds on the minors are closed conditions** if `T ×_B X` is quasi-compact. Let `c` be any
point of the Beilinson–Drinfeld Grassmannian over `T`. For all coweights `ω` there is an ideal sheaf
`K` on `T` such that the pullback of `c` along `φ : T' ⟶ T` has minors bounded by `ω` if and only if
`φ` factors through `V(K)`. -/
theorem Point.exists_forall_isMinorBounded_map_iff [CompactSpace ↥(pullback T.hom f)]
    (c : Point f p n T) (ω : I → Fin n → ℤ) : ∃ K : T.left.IdealSheafData, ∀ ⦃T' : Over B⦄
      (φ : T' ⟶ T), (c.map φ).IsMinorBounded ω ↔ K ≤ φ.left.ker := by
  obtain ⟨x, C, rfl⟩ := c.exists_mk_eq
  -- For every `r`, the poles of the `r`-th exterior powers are bounded by a multiple `m r` of the
  -- graphs of the legs.
  have hm (r : ℕ) := (Filter.eventually_all.mpr fun j ↦ (eventually_hasPolesBoundedBy_legsIdeal
    (FiniteLocallyFreeSheaf.exteriorPowerOpenHom r (C.modification j).hom)).and
      (eventually_hasPolesBoundedBy_legsIdeal
        (FiniteLocallyFreeSheaf.exteriorPowerOpenHom r (C.modification j).inv))).exists
  choose m hm using hm
  exact exists_forall_isMinorBounded_map_mk_iff (m := fun r _ ↦ m r) (fun r j ↦ (hm r j).1)
    (fun j ↦ (hm n j).2) ω

end

end BDGrassmannian

section Functor

open BDGrassmannian

variable (f) [IsSeparated f] [SmoothOfRelativeDimension 1 f] (p : I → Fin k) (n : ℕ)

/-- The **Beilinson–Drinfeld Grassmannian bounded by coweights**: the subfunctor of the
Beilinson–Drinfeld Grassmannian of `GL_n` of points with legs `(x_i)` whose minors are bounded by
the coweights `ω_i`, so that the `r`-th exterior powers of the modifications have poles bounded by
`∑ (ω_{i,1} + ⋯ + ω_{i,r}) Γ_{x_i}`, with equality of divisors for the determinant. -/
def bdGrassmannianMinorBounded (ω : I → Fin n → ℤ) : Subfunctor (bdGrassmannian f p n) where
  obj _ := {c | c.IsMinorBounded ω}
  map φ _ hc := Point.IsMinorBounded.map hc φ.unop

variable {ω ω' : I → Fin n → ℤ}

variable {f p n} in
/-- A point lies in the subfunctor bounded by `ω` if and only if its minors are bounded by `ω`. -/
@[simp]
lemma mem_bdGrassmannianMinorBounded_obj_iff {T : (Over B)ᵒᵖ} {c : (bdGrassmannian f p n).obj T} :
    c ∈ (bdGrassmannianMinorBounded f p n ω).obj T ↔ Point.IsMinorBounded ω c := (Iff.rfl)

/-- The subfunctors bounded by coweights grow with the coweights in the dominance order: the one for
`ω` is contained in the one for `ω'` if `Dominates (ω i) (ω' i)` for all `i`, that is, if the
partial sums of `ω_i` are at most those of `ω'_i`, with equal totals. -/
theorem bdGrassmannianMinorBounded_mono (h : ∀ i, Dominates (ω i) (ω' i)) :
    bdGrassmannianMinorBounded f p n ω ≤ bdGrassmannianMinorBounded f p n ω' :=
  fun _ _ hc ↦ mem_bdGrassmannianMinorBounded_obj_iff.mpr <|
    (mem_bdGrassmannianMinorBounded_obj_iff.mp hc).mono h

/-- **The points bounded by the coweights `0` are the unit points.** -/
theorem bdGrassmannianMinorBounded_zero :
    bdGrassmannianMinorBounded f p n 0 = Subfunctor.range (bdGrassmannianUnit f p n) := by
  rw [← bdGrassmannianBounded_zero]
  ext T c
  obtain ⟨x, C, rfl⟩ := Point.exists_mk_eq c
  -- Both conditions say that the modifications are restrictions of isomorphisms of bundles.
  refine (mem_bdGrassmannianMinorBounded_obj_iff.trans Point.isMinorBounded_mk).trans
    (Iff.trans ?_ (mem_bdGrassmannianBounded_obj_iff.trans Point.isPoleBounded_mk).symm)
  rw [neg_zero, minorLegsIdeal_zero, legsIdeal_zero,
    ModificationChain.isMinorBounded_top_iff fun _ ↦ inferInstance,
    ModificationChain.isPoleBounded_top_iff fun _ ↦ inferInstance]

/-- The unit section lies in the subfunctor bounded by `ω` if `Dominates 0 (ω i)` for all `i`, that
is, if the partial sums of `ω_i` are nonnegative and its total is `0`. -/
theorem range_bdGrassmannianUnit_le_bdGrassmannianMinorBounded (h : ∀ i, Dominates 0 (ω i)) :
    Subfunctor.range (bdGrassmannianUnit f p n) ≤ bdGrassmannianMinorBounded f p n ω :=
  (bdGrassmannianMinorBounded_zero f p n).symm.trans_le (bdGrassmannianMinorBounded_mono f p n h)

end Functor

section Reindex

variable {I J : Type w} [Fintype I] [Fintype J] [DecidableEq J] (f) [IsSeparated f]
  [SmoothOfRelativeDimension 1 f] {ζ : I → J} (q : J → Fin k) (n : ℕ)

/-- **Coweights add up along diagonals.** Under the morphism of Beilinson–Drinfeld Grassmannians
which repeats legs along a surjection `ζ : I → J`, the preimage of the subfunctor bounded by the
coweights `ω_i` is the one bounded by the sums of the `ω_i` over the fibres of `ζ`. -/
theorem bdGrassmannianMinorBounded_preimage_bdGrassmannianReindex (hζ : ζ.Surjective)
    (ω : I → Fin n → ℤ) :
    (bdGrassmannianMinorBounded f (q ∘ ζ) n ω).preimage (bdGrassmannianReindex f q n hζ) =
      bdGrassmannianMinorBounded f q n fun l ↦ ∑ i with ζ i = l, ω i := by
  ext T c
  rw [Subfunctor.preimage_obj, Set.mem_preimage, mem_bdGrassmannianMinorBounded_obj_iff,
    mem_bdGrassmannianMinorBounded_obj_iff]
  -- The morphism sends `c` to `c.reindex hζ`, by definition.
  exact BDGrassmannian.Point.isMinorBounded_reindex_iff hζ c

end Reindex

end
end TauCeti.AlgebraicGeometry
