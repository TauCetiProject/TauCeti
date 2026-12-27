/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.DGAlgebra
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Support

/-!
# Relative classes in the algebra of cubical chains

For a subspace `A` of a space `X`, this file expresses in the algebra of normalized cubical chains
`TauCeti.normalizedCubicalChainAlgebra X k` that an element represents a class of the relative
cubical homology `Hₙ(X, A)`, or a class of the cubical homology `Hₘ(A)` of the subspace. The
prescribed-boundary lift `TopPair.exists_boundary_eq_of_cubicalHomologyδ_eq` becomes
`TauCeti.IsRepresentingCycle.exists_isRepresentingChain`: if `b` is a cycle of `A` representing
the image of `μ ∈ Hₘ₊₁(X, A)` under the connecting morphism, some chain representing `μ` has
differential `b`.

## Main definitions

* `TauCeti.IsRepresentingChain`: an element of the algebra of normalized cubical chains is a
  chain of dimension `n` which is a relative cycle with a given class of `Hₙ(X, A)`.
* `TauCeti.IsRepresentingCycle`: an element is the image of an `m`-cycle of `A` with a given
  class of `Hₘ(A)`.

## Main results

* `TauCeti.cubicalChainDifferential_lof_iCycles`,
  `TauCeti.exists_iCycles_eq_of_cubicalChainDifferential_lof_eq_zero`,
  `TauCeti.exists_iCycles_eq_of_mem_cubicalChainGrading`: the cycles of the normalized cubical
  chain complex of a space are the homogeneous elements of the algebra of cubical chains with
  differential zero.
* `TauCeti.exists_isRepresentingChain`: every relative class is represented.
* `TauCeti.IsRepresentingChain.map`: the push-forward of a representing chain along a map of
  pairs represents the image of the class.
* `TauCeti.IsRepresentingChain.sub_cubicalChainDifferential_add`: a representing chain changed by
  a boundary and by a chain of `A` represents the same class.
* `TauCeti.IsRepresentingCycle.exists_isRepresentingChain`: a relative class is represented by a
  chain with a prescribed boundary.
* `TauCeti.IsRepresentingChain.exists_cubicalChainDifferential_eq_sub_add`: when
  `Hₙ(X) → Hₙ(X, A)` is injective, a cycle `a - a' + b` with `a`, `a'` representing the same
  relative class and `b` a chain of `A` is a boundary.
* `TauCeti.exists_forall_cubicalChainDifferential_eq_and_isRepresentingChain`: under the gluing
  condition, a family of chains with prescribed boundaries representing prescribed relative
  classes exists, when the prescribed boundary of each chain only depends on the chains of
  smaller dimension.
* `TauCeti.exists_forall_cubicalChainDifferential_eq_of_injective`: when the prescribed
  boundaries are cycles `a - a' + b` with `a`, `a'` representing the same relative class and `b`
  a chain of the subspace, and the maps `Hₙ(X) → Hₙ(X, A)` are injective, a family of chains with
  these boundaries exists.
* `TopPair.exists_isCubicalRepresentative_of_differential_mem`,
  `TopPair.IsCubicalRepresentative.differential_mem`,
  `TopPair.IsCubicalRepresentative.eq_zero_iff_exists_sub_differential_mem`: for a pair
  `P`, on the graded chains `TauCeti.cubicalChainModule` of its ambient space, a chain represents a
  relative class exactly when its differential is supported in the subspace, and the class is
  zero exactly when the chain is a differential modulo chains supported in the subspace.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TauCeti

open NormalizedCubicalChain

variable {k : Type u} [CommRing k] {X : TopCat.{u}} {A : Set X}

section Cycles

variable {Y : Type u} [TopologicalSpace Y]

/-- A cycle of the normalized cubical chain complex has differential zero in the algebra of cubical
chains. -/
theorem cubicalChainDifferential_lof_iCycles (q : ℕ)
    (z : ((normalizedCubicalChainComplex k).obj (TopCat.of Y)).cycles q) :
    cubicalChainDifferential Y k (cubicalChainLof Y k q (normalizedCubicalChainComplexXEquiv _ q
      (((normalizedCubicalChainComplex k).obj (TopCat.of Y)).iCycles q z))) = 0 := by
  cases q with
  | zero => exact cubicalChainDifferential_lof_zero _ _ _
  | succ q =>
    have h := normalizedCubicalChainComplexXEquiv_d_apply (R := k) (TopCat.of Y) q
      (((normalizedCubicalChainComplex k).obj (TopCat.of Y)).iCycles (q + 1) z)
    rw [HomologicalComplex.moduleCat_d_iCycles_apply, map_zero] at h
    rw [cubicalChainDifferential_lof_succ]
    exact (congrArg (cubicalChainLof Y k q) h.symm).trans (map_zero _)

/-- A chain with differential zero in the algebra of cubical chains is a cycle of the normalized
cubical chain complex. -/
theorem exists_iCycles_eq_of_cubicalChainDifferential_lof_eq_zero (q : ℕ)
    {a : NormalizedCubicalChain Y k q}
    (ha : cubicalChainDifferential Y k (cubicalChainLof Y k q a) = 0) :
    ∃ z : ((normalizedCubicalChainComplex k).obj (TopCat.of Y)).cycles q,
      normalizedCubicalChainComplexXEquiv _ q
        (((normalizedCubicalChainComplex k).obj (TopCat.of Y)).iCycles q z) = a := by
  cases q with
  | zero =>
    -- The differential `d 0 0` is the zero map. Since `a` is typed as a normalized chain rather
    -- than an element of `X 0`, `LinearMap.zero_apply` closes the goal by `exact`, not by `rw`.
    exact ⟨_, HomologicalComplex.iCycles_moduleCatCyclesMk
      ((normalizedCubicalChainComplex k).obj (TopCat.of Y)) 0 a 0 (by simp)
      (by simp only [ComplexShape.down_Rel, zero_add, one_ne_zero, not_false_eq_true,
            HomologicalComplex.shape, ModuleCat.hom_zero]
          exact LinearMap.zero_apply _)⟩
  | succ q =>
    rw [cubicalChainDifferential_lof_succ] at ha
    have hd : boundary _ k q a = 0 :=
      DirectSum.of_injective q (by simpa [DirectSum.lof_eq_of] using ha)
    exact ⟨_, HomologicalComplex.iCycles_moduleCatCyclesMk
      ((normalizedCubicalChainComplex k).obj (TopCat.of Y)) (q + 1) a q (by simp)
      ((normalizedCubicalChainComplexXEquiv_d_apply (R := k) (TopCat.of Y) q a).trans hd)⟩

/-- A homogeneous element of cohomological degree `-q` with differential zero in the algebra of
cubical chains is a cycle of the normalized cubical chain complex. -/
theorem exists_iCycles_eq_of_mem_cubicalChainGrading (q : ℕ)
    {a : normalizedCubicalChainAlgebra Y k} (ha : a ∈ cubicalChainGrading Y k (-(q : ℤ)))
    (hda : cubicalChainDifferential Y k a = 0) :
    ∃ z : ((normalizedCubicalChainComplex k).obj (TopCat.of Y)).cycles q,
      cubicalChainLof Y k q (normalizedCubicalChainComplexXEquiv _ q
        (((normalizedCubicalChainComplex k).obj (TopCat.of Y)).iCycles q z)) = a := by
  obtain ⟨a, rfl⟩ := exists_cubicalChainLof_eq ha q (neg_neg _).symm
  obtain ⟨z, hz⟩ := exists_iCycles_eq_of_cubicalChainDifferential_lof_eq_zero q hda
  exact ⟨z, by rw [hz]⟩

end Cycles

/-- An element `a` of the algebra of normalized cubical chains of `X` **represents** the class `μ`
of the relative cubical homology `Hₙ(X, A)` when it is a chain of dimension `n` whose image in
the relative chains is a relative cycle with class `μ`. -/
def IsRepresentingChain {n : ℕ} (a : normalizedCubicalChainAlgebra X k)
    (μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n) : Prop :=
  ∃ c : NormalizedCubicalChain X k n, cubicalChainLof X k n c = a ∧
    (TopPair.ofSubset A).IsCubicalRepresentative k c μ

theorem isRepresentingChain_iff {n : ℕ} (a : normalizedCubicalChainAlgebra X k)
    (μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n) :
    IsRepresentingChain a μ ↔ ∃ c : NormalizedCubicalChain X k n, cubicalChainLof X k n c = a ∧
      (TopPair.ofSubset A).IsCubicalRepresentative k c μ :=
  Iff.rfl

/-- A chain representing a class of `Hₙ(X, A)` has cohomological degree `-n`. -/
theorem IsRepresentingChain.mem_cubicalChainGrading {n : ℕ} {a : normalizedCubicalChainAlgebra X k}
    {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n} (ha : IsRepresentingChain a μ) :
    a ∈ cubicalChainGrading X k (-(n : ℤ)) := by
  obtain ⟨c, rfl, -⟩ := ha
  exact cubicalChainLof_mem X k c

/-- A multiple of a chain representing a relative class represents the same multiple of the
class. -/
theorem IsRepresentingChain.smul {n : ℕ} {a : normalizedCubicalChainAlgebra X k}
    {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n} (ha : IsRepresentingChain a μ)
    (r : k) : IsRepresentingChain (r • a) (r • μ) := by
  obtain ⟨c, rfl, hc⟩ := ha
  exact ⟨r • c, map_smul _ _ _, hc.smul r⟩

variable (A) in
/-- Every class of the relative cubical homology `Hₙ(X, A)` is represented by a chain. -/
theorem exists_isRepresentingChain {n : ℕ}
    (μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n) :
    ∃ a : normalizedCubicalChainAlgebra X k, IsRepresentingChain a μ := by
  obtain ⟨c, hc⟩ := (TopPair.ofSubset A).exists_isCubicalRepresentative k μ
  exact ⟨_, c, rfl, hc⟩

/-- **Push-forward of a representing chain.** If `a` represents the class `μ` of `Hₙ(X, A)` and
the continuous map `g : X → Y` carries `A` into `B`, then the push-forward of `a` along `g`
represents the image of `μ` in `Hₙ(Y, B)`. -/
theorem IsRepresentingChain.map {Y : TopCat.{u}} {B : Set Y} (g : X ⟶ Y) (hg : Set.MapsTo g A B)
    {n : ℕ} {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n}
    {a : normalizedCubicalChainAlgebra X k} (ha : IsRepresentingChain a μ) :
    IsRepresentingChain (cubicalChainSumMap k g.hom a)
      ((HomologicalComplex.homologyMap
        (TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap g hg)) n).hom μ) := by
  obtain ⟨c, rfl, hc⟩ := ha
  refine ⟨_, ?_, hc.map (TopPair.ofSubsetMap g hg)⟩
  rw [cubicalChainSumMap_lof, TopPair.ofSubsetMap_fst]

/-- **Representing chains up to boundaries and chains of the subspace.** If `a` represents the
class `μ` of `Hₙ(X, A)`, then so does `a - ∂ e + b`, for an `(n + 1)`-chain `e` of `X` and an
`n`-chain `b` of `A` pushed forward to `X`. -/
theorem IsRepresentingChain.sub_cubicalChainDifferential_add {n : ℕ}
    {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n}
    {a : normalizedCubicalChainAlgebra X k} (ha : IsRepresentingChain a μ)
    {e : normalizedCubicalChainAlgebra X k} (he : e ∈ cubicalChainGrading X k (-((n + 1 : ℕ) : ℤ)))
    {b : normalizedCubicalChainAlgebra A k} (hb : b ∈ cubicalChainGrading A k (-(n : ℤ))) :
    IsRepresentingChain
      (a - cubicalChainDifferential X k e + cubicalChainSumMap k (ContinuousMap.subtypeVal A) b)
      μ := by
  obtain ⟨c, rfl, hc⟩ := ha
  obtain ⟨e, rfl⟩ := exists_cubicalChainLof_eq he (n + 1) (neg_neg _).symm
  obtain ⟨b, rfl⟩ := exists_cubicalChainLof_eq hb n (neg_neg _).symm
  -- The boundary `∂ e` represents the zero class.
  have hc' := hc.sub (TopPair.isCubicalRepresentative_d (P := TopPair.ofSubset A) e)
  have hde : ((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).fst).d (n + 1) n e =
      boundary X k n e :=
    normalizedCubicalChainComplex_obj_d_apply _ n e
  rw [sub_zero, hde] at hc'
  refine ⟨c - boundary X k n e + NormalizedCubicalChain.map k (ContinuousMap.subtypeVal A) n b,
    ?_, TopPair.IsCubicalRepresentative.of_sub_mem_range (c' := c - boundary X k n e) hc'
      ⟨b, (add_sub_cancel_left _ _).symm⟩⟩
  rw [cubicalChainDifferential_lof_succ, cubicalChainSumMap_lof, map_add, map_sub]

/-- An element `a` of the algebra of normalized cubical chains of `X` is a **cycle of `A`
representing** the class `ν` of the cubical homology `Hₘ(A)` when it is the image of an
`m`-cycle of `A` whose class is `ν`. -/
def IsRepresentingCycle {m : ℕ} (a : normalizedCubicalChainAlgebra X k)
    (ν : ((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).snd).homology m) : Prop :=
  ∃ z : ((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).snd).cycles m,
    cubicalChainLof X k m (map k (TopPair.ofSubset A).map.hom m
        ((((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).snd).iCycles m).hom z)) =
      a ∧
    (((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).snd).homologyπ m).hom z = ν

theorem isRepresentingCycle_iff {m : ℕ} (a : normalizedCubicalChainAlgebra X k)
    (ν : ((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).snd).homology m) :
    IsRepresentingCycle a ν ↔
      ∃ z : ((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).snd).cycles m,
        cubicalChainLof X k m (map k (TopPair.ofSubset A).map.hom m
            ((((normalizedCubicalChainComplex k).obj
              (TopPair.ofSubset A).snd).iCycles m).hom z)) = a ∧
        (((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).snd).homologyπ m).hom z =
          ν :=
  Iff.rfl

/-- A cycle of `A` representing a class of `Hₘ(A)` has cohomological degree `-m`. -/
theorem IsRepresentingCycle.mem_cubicalChainGrading {m : ℕ}
    {a : normalizedCubicalChainAlgebra X k}
    {ν : ((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).snd).homology m}
    (ha : IsRepresentingCycle a ν) : a ∈ cubicalChainGrading X k (-(m : ℤ)) := by
  obtain ⟨z, rfl, -⟩ := ha
  exact cubicalChainLof_mem X k _

/-- A cycle of `A` representing a class of `Hₘ(A)` has differential zero. -/
theorem IsRepresentingCycle.cubicalChainDifferential_eq_zero {m : ℕ}
    {a : normalizedCubicalChainAlgebra X k}
    {ν : ((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).snd).homology m}
    (ha : IsRepresentingCycle a ν) : cubicalChainDifferential X k a = 0 := by
  obtain ⟨z, rfl, -⟩ := ha
  rcases m with _ | j
  · exact cubicalChainDifferential_lof_zero X k _
  · have hz : boundary _ k j
        ((((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).snd).iCycles (j + 1)).hom
          z) = 0 :=
      (normalizedCubicalChainComplex_obj_d_apply _ j _).symm.trans
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (((normalizedCubicalChainComplex k).obj (TopPair.ofSubset A).snd).iCycles_d
            (j + 1) j)) z)
    refine (cubicalChainDifferential_lof_succ X k j _).trans ?_
    refine (congrArg (cubicalChainLof X k j) ?_).trans (map_zero _)
    exact (LinearMap.congr_fun (map_boundary k (TopPair.ofSubset A).map.hom j) _).symm.trans
      ((congrArg (map k (TopPair.ofSubset A).map.hom j) hz).trans (map_zero _))

/-- **A relative class is represented by a chain with a prescribed boundary**, in the algebra of
cubical chains: if `b` is a cycle of `A` representing the image of `μ ∈ Hₙ(X, A)` under the
connecting morphism `Hₙ(X, A) → Hₘ(A)`, `n = m + 1`, some chain representing `μ` has
differential `b`. -/
theorem IsRepresentingCycle.exists_isRepresentingChain {n m : ℕ} (h : m + 1 = n)
    {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n}
    {b : normalizedCubicalChainAlgebra X k}
    (hb : IsRepresentingCycle b (((TopPair.ofSubset A).cubicalHomologyδ k n m h).hom μ)) :
    ∃ a : normalizedCubicalChainAlgebra X k,
      IsRepresentingChain a μ ∧ cubicalChainDifferential X k a = b := by
  subst h
  obtain ⟨z, rfl, hz⟩ := hb
  obtain ⟨c, r, hbd, hr, hrμ⟩ :=
    (TopPair.ofSubset A).exists_boundary_eq_of_cubicalHomologyδ_eq k m μ z hz.symm
  exact ⟨_, ⟨c, rfl, (TopPair.isCubicalRepresentative_iff c μ).2 ⟨r, hr, hrμ⟩⟩,
    (cubicalChainDifferential_lof_succ X k m c).trans (congrArg _ hbd)⟩

/-- **A cycle with vanishing relative class is a boundary** when the relative class determines
the absolute one. Let `a` and `a'` represent the same class of `Hₙ(X, A)` and let `b` be an
`n`-chain of `A`, pushed forward to `X`. If `a - a' + b` is a cycle of `X` and the map
`Hₙ(X) → Hₙ(X, A)` is injective, then `a - a' + b` is the boundary of an `(n + 1)`-chain of `X`.
The relative class of the cycle is that of `a - a'`, which vanishes. The injectivity holds for
instance when `Hₙ(A) = 0`, as for a compact `n`-manifold `X` with boundary `A`. -/
theorem IsRepresentingChain.exists_cubicalChainDifferential_eq_sub_add {n : ℕ}
    {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n}
    {a a' : normalizedCubicalChainAlgebra X k} (ha : IsRepresentingChain a μ)
    (ha' : IsRepresentingChain a' μ)
    {b : normalizedCubicalChainAlgebra A k} (hb : b ∈ cubicalChainGrading A k (-(n : ℤ)))
    (hc : cubicalChainDifferential X k
      (a - a' + cubicalChainSumMap k (ContinuousMap.subtypeVal A) b) = 0)
    (hinj : Function.Injective (HomologicalComplex.homologyMap
      (cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset A).map)) n).hom) :
    ∃ e : normalizedCubicalChainAlgebra X k, e ∈ cubicalChainGrading X k (-((n + 1 : ℕ) : ℤ)) ∧
      cubicalChainDifferential X k e =
        a - a' + cubicalChainSumMap k (ContinuousMap.subtypeVal A) b := by
  obtain ⟨c, rfl, hcμ⟩ := ha
  obtain ⟨r, hcr, rfl⟩ :=
    (TopPair.isCubicalRepresentative_iff (P := TopPair.ofSubset A) c _).1 hcμ
  obtain ⟨c', rfl, hcμ'⟩ := ha'
  obtain ⟨r', hcr', hr'⟩ :=
    (TopPair.isCubicalRepresentative_iff (P := TopPair.ofSubset A) c' _).1 hcμ'
  obtain ⟨b, rfl⟩ : ∃ b₀ : NormalizedCubicalChain A k n, cubicalChainLof A k n b₀ = b := by
    rcases (mem_cubicalChainGrading_iff _ k).1 hb with rfl | ⟨m, y, hm, rfl⟩
    · exact ⟨0, map_zero _⟩
    · obtain rfl : m = n := by omega
      exact ⟨y, rfl⟩
  rw [cubicalChainSumMap_lof, ← map_sub, ← map_add] at hc ⊢
  -- The chain `c - c' + b` is a cycle of `X`.
  have hd : ((normalizedCubicalChainComplex k).obj X).d n (n - 1)
      (c - c' + NormalizedCubicalChain.map k (ContinuousMap.subtypeVal A) n b) = 0 := by
    rcases n with _ | m
    · rw [HomologicalComplex.shape _ 0 (0 - 1) (by simp)]
      exact LinearMap.zero_apply _
    · rw [cubicalChainDifferential_lof_succ] at hc
      exact (normalizedCubicalChainComplex_obj_d_apply X m _).trans
        (DirectSum.of_injective (β := fun i ↦ NormalizedCubicalChain X k i) m
          (hc.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := TopPair.exists_boundary_eq_sub_add_map_of_injective k (TopPair.ofSubset A) n
    c c' b hd r r' hcr hcr' hr'.symm hinj
  exact ⟨cubicalChainLof X k (n + 1) y, cubicalChainLof_mem X k y,
    (cubicalChainDifferential_lof_succ X k n y).trans (congrArg (cubicalChainLof X k n) hy)⟩

/-! ### Families of chains with prescribed boundaries -/

section Induction

variable {P Q : Type*} [Finite P] [Finite Q] {N : P → Q → TopCat.{u}} {k : Type u} [CommRing k]
  {A : ∀ x y, Set (N x y)} {deg : P → Q → ℤ} {n : P → Q → ℕ}
  {F : (∀ x y, normalizedCubicalChainAlgebra (N x y) k) →
    ∀ x y, normalizedCubicalChainAlgebra (N x y) k}
  {μ : ∀ x y, ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology (n x y)}

/-- **Families of chains with prescribed boundaries representing prescribed classes.** Let
`deg x y` be the cohomological degree of the chain of the pair `(x, y)`, so that it is a chain of
dimension `-deg x y`, and let `μ x y` be a class of the relative cubical homology
`H_{n x y}(N x y, A x y)`, where `n x y = -deg x y` whenever `deg x y ≤ 0`. Let `F s x y` be the
prescribed boundary of the chain of `(x, y)` for a family `s` of chains of these degrees,
depending only on the chains of the pairs of smaller dimension and vanishing in dimension at most
zero. Suppose the **gluing condition**: whenever `s` has the prescribed boundaries and represents
the classes `μ` at the pairs of smaller dimension, and `n x y = m + 1`, `F s x y` is the image of
an `m`-cycle of `A x y` whose class is the image of `μ x y` under the connecting morphism
`H_{m+1}(N x y, A x y) → H_m(A x y)`. Then some family of chains of these degrees has the
prescribed boundaries and represents the classes `μ` at all pairs of dimension at least zero. -/
theorem exists_forall_cubicalChainDifferential_eq_and_isRepresentingChain
    (hn : ∀ x y, deg x y ≤ 0 → deg x y = -(n x y : ℤ))
    (hF : ∀ (s s' : ∀ x y, normalizedCubicalChainAlgebra (N x y) k) x y,
      (∀ x y, s x y ∈ cubicalChainGrading (N x y) k (deg x y)) →
      (∀ x y, s' x y ∈ cubicalChainGrading (N x y) k (deg x y)) →
      (∀ x' y', deg x y < deg x' y' → s x' y' = s' x' y') → F s x y = F s' x y)
    (hF₀ : ∀ (s : ∀ x y, normalizedCubicalChainAlgebra (N x y) k) x y,
      (∀ x y, s x y ∈ cubicalChainGrading (N x y) k (deg x y)) → 0 ≤ deg x y → F s x y = 0)
    (hglue : ∀ (s : ∀ x y, normalizedCubicalChainAlgebra (N x y) k) x y (m : ℕ)
      (hm : n x y = m + 1), deg x y ≤ 0 →
      (∀ x y, s x y ∈ cubicalChainGrading (N x y) k (deg x y)) →
      (∀ x' y', deg x y < deg x' y' →
        cubicalChainDifferential (N x' y') k (s x' y') = F s x' y' ∧
          (deg x' y' ≤ 0 → IsRepresentingChain (s x' y') (μ x' y'))) →
      IsRepresentingCycle (F s x y)
        (((TopPair.ofSubset (A x y)).cubicalHomologyδ k (n x y) m hm.symm).hom (μ x y))) :
    ∃ s : ∀ x y, normalizedCubicalChainAlgebra (N x y) k,
      (∀ x y, s x y ∈ cubicalChainGrading (N x y) k (deg x y)) ∧
      ∀ x y, cubicalChainDifferential (N x y) k (s x y) = F s x y ∧
        (deg x y ≤ 0 → IsRepresentingChain (s x y) (μ x y)) := by
  refine exists_forall_mem_cubicalChainGrading_of_forall_exists
    (fun s x y c ↦ cubicalChainDifferential (N x y) k c = F s x y ∧
      (deg x y ≤ 0 → IsRepresentingChain c (μ x y)))
    (fun s s' x y c hs hs' hss' hc ↦ by rwa [← hF s s' x y hs hs' hss']) fun s x y hs hd ↦ ?_
  by_cases hpos : 0 < deg x y
  · -- In positive degree the chain vanishes, and so does the prescribed boundary.
    refine ⟨0, zero_mem _, ?_, fun h ↦ by omega⟩
    rw [hF₀ s x y hs hpos.le]
    exact map_zero _
  have hdeg := hn x y (by omega)
  by_cases h₀ : n x y = 0
  · -- In dimension zero the prescribed boundary vanishes, and so does that of any chain.
    obtain ⟨c, hc⟩ := exists_isRepresentingChain (A x y) (μ x y)
    have hmem : c ∈ cubicalChainGrading (N x y) k (deg x y) := hdeg ▸ hc.mem_cubicalChainGrading
    refine ⟨c, hmem, ?_, fun _ ↦ hc⟩
    rw [cubicalChainDifferential_eq_zero_of_nonneg _ _ (by omega) hmem, hF₀ s x y hs (by omega)]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero h₀
    obtain ⟨c, hc, hdc⟩ := IsRepresentingCycle.exists_isRepresentingChain hm.symm
      (hglue s x y m hm (by omega) hs hd)
    exact ⟨c, hdeg ▸ hc.mem_cubicalChainGrading, hdc, fun _ ↦ hc⟩

/-- **Families of chains bounding cycles with vanishing relative classes.** Let `deg x y` be the
cohomological degree of the chain of the pair `(x, y)`, and let `μ x y` be a class of the relative
cubical homology `H_{n x y}(N x y, A x y)`, where `n x y + 1 = -deg x y` whenever `deg x y < 0`.
Let `F s x y` be the prescribed boundary of the chain of `(x, y)` for a family `s` of chains of
these degrees, depending only on the chains of the pairs of smaller dimension and vanishing in
dimension at most zero. Suppose that, whenever `s` has the prescribed boundaries at the pairs of
smaller dimension and `deg x y < 0`, `F s x y` is a cycle of the form `a - a' + b` with `a` and
`a'` representing `μ x y` and `b` an `n x y`-chain of `A x y`, and that the maps
`H_{n x y}(N x y) → H_{n x y}(N x y, A x y)` are injective. Then some family of chains of these
degrees has the prescribed boundaries: each cycle `F s x y` has vanishing relative class, so it
is a boundary by `TauCeti.IsRepresentingChain.exists_cubicalChainDifferential_eq_sub_add`. -/
theorem exists_forall_cubicalChainDifferential_eq_of_injective
    (hn : ∀ x y, deg x y < 0 → deg x y = -((n x y + 1 : ℕ) : ℤ))
    (hF : ∀ (s s' : ∀ x y, normalizedCubicalChainAlgebra (N x y) k) x y,
      (∀ x y, s x y ∈ cubicalChainGrading (N x y) k (deg x y)) →
      (∀ x y, s' x y ∈ cubicalChainGrading (N x y) k (deg x y)) →
      (∀ x' y', deg x y < deg x' y' → s x' y' = s' x' y') → F s x y = F s' x y)
    (hF₀ : ∀ (s : ∀ x y, normalizedCubicalChainAlgebra (N x y) k) x y,
      (∀ x y, s x y ∈ cubicalChainGrading (N x y) k (deg x y)) → 0 ≤ deg x y → F s x y = 0)
    (hinj : ∀ x y, deg x y < 0 → Function.Injective (HomologicalComplex.homologyMap
      (cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset (A x y)).map))
        (n x y)).hom)
    (hcycle : ∀ (s : ∀ x y, normalizedCubicalChainAlgebra (N x y) k) x y, deg x y < 0 →
      (∀ x y, s x y ∈ cubicalChainGrading (N x y) k (deg x y)) →
      (∀ x' y', deg x y < deg x' y' →
        cubicalChainDifferential (N x' y') k (s x' y') = F s x' y') →
      cubicalChainDifferential (N x y) k (F s x y) = 0 ∧
        ∃ (a a' : normalizedCubicalChainAlgebra (N x y) k)
          (b : normalizedCubicalChainAlgebra (A x y) k),
          IsRepresentingChain a (μ x y) ∧ IsRepresentingChain a' (μ x y) ∧
          b ∈ cubicalChainGrading (A x y) k (-(n x y : ℤ)) ∧
          F s x y = a - a' + cubicalChainSumMap k (ContinuousMap.subtypeVal (A x y)) b) :
    ∃ s : ∀ x y, normalizedCubicalChainAlgebra (N x y) k,
      (∀ x y, s x y ∈ cubicalChainGrading (N x y) k (deg x y)) ∧
      ∀ x y, cubicalChainDifferential (N x y) k (s x y) = F s x y := by
  refine exists_forall_mem_cubicalChainGrading_of_forall_exists
    (fun s x y c ↦ cubicalChainDifferential (N x y) k c = F s x y)
    (fun s s' x y c hs hs' hss' hc ↦ hc.trans (hF s s' x y hs hs' hss')) fun s x y hs hd ↦ ?_
  by_cases h₀ : 0 ≤ deg x y
  · -- In nonnegative degree the prescribed boundary vanishes.
    exact ⟨0, zero_mem _, (map_zero _).trans (hF₀ s x y hs h₀).symm⟩
  obtain ⟨hc, a, a', b, ha, ha', hb, hFs⟩ := hcycle s x y (by omega) hs hd
  rw [hFs] at hc ⊢
  obtain ⟨e, he, hde⟩ := ha.exists_cubicalChainDifferential_eq_sub_add ha' hb hc
    (hinj x y (by omega))
  exact ⟨e, by rwa [hn x y (by omega)], hde⟩

end Induction

end TauCeti

/-! ### Relative classes on the graded chains of a pair -/

namespace TopPair

open TauCeti

variable {k : Type u} [CommRing k] {P : TopPair.{u}} {n : ℕ} (H : Type*)

/-- A chain of dimension `n` of the ambient space of a pair is supported in the subspace, as an
element of the graded chains, exactly when it is the push-forward of a chain of the subspace. -/
theorem cubicalChainModuleLof_mem_supportedIn_range_map_iff {b : NormalizedCubicalChain P.fst k n} :
    cubicalChainModuleLof P.fst H k n b ∈ cubicalChainModuleSupportedIn H k (Set.range P.map) ↔
      b ∈ LinearMap.range (NormalizedCubicalChain.map k P.map.hom n) := by
  rw [cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff,
    ← NormalizedCubicalChain.range_map_eq_supportedIn_range k P.isEmbedding_map.isInducing]

/-- A chain of the ambient space of a pair whose differential, in the graded chains, is supported
in the subspace represents a relative class. -/
theorem exists_isCubicalRepresentative_of_differential_mem (b : NormalizedCubicalChain P.fst k n)
    (hb : cubicalChainModuleDifferential P.fst H k (cubicalChainModuleLof P.fst H k n b) ∈
      cubicalChainModuleSupportedIn H k (Set.range P.map)) :
    ∃ x, P.IsCubicalRepresentative k b x := by
  cases n with
  | zero => exact exists_isCubicalRepresentative_of_dim_zero b
  | succ n =>
    rw [cubicalChainModuleDifferential_lof_succ,
      cubicalChainModuleLof_mem_supportedIn_range_map_iff] at hb
    obtain ⟨a, ha⟩ := hb
    exact exists_isCubicalRepresentative_of_map_eq_boundary b a ha

/-- The differential, in the graded chains, of a chain representing a relative class is supported
in the subspace. -/
theorem IsCubicalRepresentative.differential_mem {b : NormalizedCubicalChain P.fst k n}
    {x : (P.cubicalChainComplex k).homology n} (hb : P.IsCubicalRepresentative k b x) :
    cubicalChainModuleDifferential P.fst H k (cubicalChainModuleLof P.fst H k n b) ∈
      cubicalChainModuleSupportedIn H k (Set.range P.map) := by
  cases n with
  | zero =>
    rw [cubicalChainModuleDifferential_lof_zero]
    exact zero_mem _
  | succ n =>
    rw [cubicalChainModuleDifferential_lof_succ,
      cubicalChainModuleLof_mem_supportedIn_range_map_iff]
    exact hb.exists_map_eq_boundary

/-- A chain represents the zero class exactly when it is a differential, in the graded chains,
modulo the chains supported in the subspace. -/
theorem IsCubicalRepresentative.eq_zero_iff_exists_sub_differential_mem
    {b : NormalizedCubicalChain P.fst k n} {x : (P.cubicalChainComplex k).homology n}
    (hb : P.IsCubicalRepresentative k b x) :
    x = 0 ↔ ∃ a : NormalizedCubicalChain P.fst k (n + 1), cubicalChainModuleLof P.fst H k n b -
        cubicalChainModuleDifferential P.fst H k (cubicalChainModuleLof P.fst H k (n + 1) a) ∈
      cubicalChainModuleSupportedIn H k (Set.range P.map) := by
  rw [hb.eq_zero_iff_exists_map_eq]
  refine exists_congr fun a ↦ ?_
  rw [cubicalChainModuleDifferential_lof_succ, ← map_sub,
    cubicalChainModuleLof_mem_supportedIn_range_map_iff, LinearMap.mem_range]

end TopPair
