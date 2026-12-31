/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Graded
public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.AlgebraicTopology.Singular.Cubical.ChainComplex
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Order.WellFounded.Basic

/-!
# The DG algebra of normalized cubical chains of a topological monoid

For a topological monoid `G`, the graded algebra `⨁ n, C^□_n(G; R)` of
`TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Graded` is a differential graded algebra,
with the boundary as differential and `C^□_n` in cohomological degree `-n` (the convention
`C^{-n} = C_n`).  The grading and the differential make sense for the chains of any space; they
are also those of the DG right modules of chains of a space with a right action of `G`
(`TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Action`).

## Main definitions

* `TauCeti.cubicalChainGrading G R`: the `ℤ`-grading of `normalizedCubicalChainAlgebra G R`, with
  `C^□_n` in degree `-n`.
* `TauCeti.cubicalChainDifferential G R`: the boundary as an `R`-linear endomorphism.
* `TauCeti.cubicalChainSumMap R f`: the push-forward `⨁ n, C^□_n(X; R) → ⨁ n, C^□_n(Y; R)` along
  a continuous map `f : X → Y`.
* The `GradedAlgebra` instance on `cubicalChainGrading G R`.

## Main results

* `TauCeti.span_cubicalChainLof_ofCube_eq_top`: the chains of the cubes span the cubical chain
  algebra.
* `TauCeti.cubicalChainPoint_mem`, `TauCeti.cubicalChainDifferential_cubicalChainPoint`: the point
  chain `[g]` is a cycle of degree `0`.
* `TauCeti.cubicalChainPoint_sub_one_mem`,
  `TauCeti.cubicalChainDifferential_cubicalChainPoint_sub_one`: for a topological monoid, `[g] - 1`
  is a cycle of degree `0`.
* `TauCeti.cubicalChainSumMap_id`, `TauCeti.cubicalChainSumMap_comp`,
  `TauCeti.cubicalChainDifferential_cubicalChainSumMap`: the push-forward is a functorial chain map.
* `TauCeti.cubicalChainSumMap_injective`: the push-forward along an injective map is injective.
* `TauCeti.cubicalChainSumMap_cubicalChainPoint`: the push-forward sends `[x]` to `[f x]`.
* `TauCeti.cubicalChain_isDGAlgebra`: `normalizedCubicalChainAlgebra G R` with this grading and
  differential is a differential graded algebra.
* `TauCeti.cubicalChainGrading_ne_bot_of_not_isZero_homology`: nonzero homology in dimension `d`
  forces nonzero chains of cohomological degree `-d`.
* `TauCeti.exists_forall_mem_cubicalChainGrading_of_forall_exists`: families of chains of
  prescribed degrees are built one degree at a time, downwards from the largest.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
-/

public section

noncomputable section

open DirectSum

universe u

namespace TauCeti

section Grading

variable (G : Type*) [TopologicalSpace G] (R : Type*) [CommRing R]

/-- The graded piece of cohomological degree `i` of the algebra of cubical chains: the chains of
dimension `-i` when `i ≤ 0`, and zero otherwise. -/
def cubicalChainGrading (i : ℤ) : Submodule R (normalizedCubicalChainAlgebra G R) :=
  if 0 ≤ -i then LinearMap.range (cubicalChainLof G R (-i).toNat) else ⊥

/-- Membership in a graded piece: zero, or a chain of the dimension `-i`. -/
theorem mem_cubicalChainGrading_iff {i : ℤ} {x : normalizedCubicalChainAlgebra G R} :
    x ∈ cubicalChainGrading G R i ↔
      x = 0 ∨ ∃ (n : ℕ) (y : NormalizedCubicalChain G R n), (n : ℤ) = -i ∧
        cubicalChainLof G R n y = x := by
  constructor
  · intro hx
    by_cases h : 0 ≤ -i
    · simp only [cubicalChainGrading, h, ↓reduceIte] at hx
      obtain ⟨y, rfl⟩ := hx
      exact Or.inr ⟨_, y, Int.toNat_of_nonneg h, rfl⟩
    · simp only [cubicalChainGrading, h, ↓reduceIte, Submodule.mem_bot] at hx
      exact Or.inl hx
  · rintro (rfl | ⟨n, y, hn, rfl⟩)
    · exact zero_mem _
    · have h : 0 ≤ -i := by omega
      have hn' : (-i).toNat = n := by omega
      simp only [cubicalChainGrading, h, ↓reduceIte]
      have key : ∀ k : ℕ, k = n → cubicalChainLof G R n y ∈
          LinearMap.range (cubicalChainLof G R k) := by
        rintro k rfl
        exact ⟨y, rfl⟩
      exact key _ hn'

/-- The cubical chains have no elements of positive cohomological degree. -/
theorem cubicalChainGrading_eq_bot {i : ℤ} (hi : 0 < i) : cubicalChainGrading G R i = ⊥ := by
  rw [cubicalChainGrading]
  split_ifs with h
  · omega
  · rfl

/-- A chain of positive cohomological degree vanishes. -/
theorem eq_zero_of_mem_cubicalChainGrading_of_pos {i : ℤ} (hi : 0 < i)
    {x : normalizedCubicalChainAlgebra G R} (hx : x ∈ cubicalChainGrading G R i) : x = 0 := by
  rwa [cubicalChainGrading_eq_bot G R hi, Submodule.mem_bot] at hx

/-- A chain of dimension `n` lies in cohomological degree `-n`. -/
theorem cubicalChainLof_mem {n : ℕ} (y : NormalizedCubicalChain G R n) :
    cubicalChainLof G R n y ∈ cubicalChainGrading G R (-(n : ℤ)) :=
  (mem_cubicalChainGrading_iff G R).2 (Or.inr ⟨n, y, by simp, rfl⟩)

/-- The chains of the cubes span the cubical chain algebra over `R`. -/
theorem span_cubicalChainLof_ofCube_eq_top :
    Submodule.span R (Set.range fun p : Σ n, SingularCube G n ↦
      cubicalChainLof G R p.1 (NormalizedCubicalChain.ofCube G R p.2)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun a ↦ ?_
  induction a using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of n y =>
    rw [← DirectSum.lof_eq_of R]
    induction y using NormalizedCubicalChain.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul r y hy => rw [map_smul]; exact Submodule.smul_mem _ r hy
    | ofCube σ => exact Submodule.subset_span ⟨⟨n, σ⟩, rfl⟩
  | add a a' ha ha' => exact Submodule.add_mem _ ha ha'

variable {G R} in
/-- The point chain `[g]` lies in degree `0`. -/
theorem cubicalChainPoint_mem (g : G) : cubicalChainPoint G R g ∈ cubicalChainGrading G R 0 :=
  (mem_cubicalChainGrading_iff G R).2 (Or.inr ⟨0, _, by simp, (cubicalChainPoint_def g).symm⟩)

variable {G R} in
/-- A chain of cohomological degree `-n` is a chain of dimension `n`. -/
theorem exists_cubicalChainLof_eq {i : ℤ} {x : normalizedCubicalChainAlgebra G R}
    (hx : x ∈ cubicalChainGrading G R i) (n : ℕ) (hn : (n : ℤ) = -i) :
    ∃ y, cubicalChainLof G R n y = x := by
  rcases (mem_cubicalChainGrading_iff G R).1 hx with rfl | ⟨k, y, hk, rfl⟩
  · exact ⟨0, map_zero _⟩
  · obtain rfl : k = n := by omega
    exact ⟨y, rfl⟩

variable {G R} in
/-- A chain of cohomological degree `-n` is the image of its component of dimension `n`. -/
theorem cubicalChainLof_apply_self_of_mem {n : ℕ} {x : normalizedCubicalChainAlgebra G R}
    (hx : x ∈ cubicalChainGrading G R (-(n : ℤ))) : cubicalChainLof G R n (x n) = x := by
  obtain ⟨y, rfl⟩ := exists_cubicalChainLof_eq hx n (neg_neg _).symm
  simp [cubicalChainLof]

/-- The decomposition of the algebra of cubical chains along its `ℤ`-grading. -/
def cubicalChainDecompose :
    normalizedCubicalChainAlgebra G R →+ ⨁ i : ℤ, cubicalChainGrading G R i :=
  DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (fun i : ℤ ↦ cubicalChainGrading G R i) (-(n : ℤ))).comp
      ((cubicalChainLof G R n).codRestrict (cubicalChainGrading G R (-(n : ℤ)))
        (cubicalChainLof_mem G R)).toAddMonoidHom

/-- The algebra of cubical chains is the internal direct sum of its graded pieces. -/
instance : DirectSum.Decomposition (cubicalChainGrading G R) :=
  DirectSum.Decomposition.ofAddHom (ℳ := cubicalChainGrading G R) (cubicalChainDecompose G R)
    (by
      refine DirectSum.addHom_ext fun n y ↦ ?_
      simp [cubicalChainDecompose, DirectSum.lof_eq_of])
    (by
      refine DirectSum.addHom_ext fun i x ↦ ?_
      obtain ⟨x, hx⟩ := x
      rcases (mem_cubicalChainGrading_iff G R).1 hx with rfl | ⟨n, y, hn, rfl⟩
      · simp only [cubicalChainDecompose, DirectSum.coeAddMonoidHom_of, AddMonoidHom.comp_apply,
          AddMonoidHom.id_apply, map_zero]
        exact (map_zero (DirectSum.of (fun i : ℤ ↦ cubicalChainGrading G R i) i)).symm
      · obtain rfl : i = -(n : ℤ) := by omega
        simp [cubicalChainDecompose, DirectSum.lof_eq_of]
        rfl)

variable [Monoid G] [ContinuousMul G]

/-- The Pontryagin product adds cohomological degrees. -/
instance : SetLike.GradedMonoid (cubicalChainGrading G R) where
  one_mem := (mem_cubicalChainGrading_iff G R).2
    (Or.inr ⟨0, NormalizedCubicalChain.one G R, by simp, by
      rw [DirectSum.lof_eq_of]
      rfl⟩)
  mul_mem := fun i j a b ha hb ↦ by
    rw [mem_cubicalChainGrading_iff] at ha hb ⊢
    rcases ha with rfl | ⟨m, y, hm, rfl⟩
    · left
      simp
    rcases hb with rfl | ⟨n, z, hn, rfl⟩
    · left
      simp
    right
    refine ⟨m + n, NormalizedCubicalChain.mul G R m n y z, by push_cast; omega, ?_⟩
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of,
      NormalizedCubicalChain.gMul_mul]

/-- The algebra of cubical chains is a `ℤ`-graded algebra. -/
instance :
    GradedAlgebra (R := R) (A := normalizedCubicalChainAlgebra G R) (cubicalChainGrading G R) :=
  { }

variable {G R} in
/-- The difference `[g] - 1` of a point chain and the unit lies in degree `0`. -/
theorem cubicalChainPoint_sub_one_mem (g : G) :
    cubicalChainPoint G R g - 1 ∈ cubicalChainGrading G R 0 :=
  sub_mem (cubicalChainPoint_mem g) (SetLike.one_mem_graded (cubicalChainGrading G R))

end Grading

/-! ### Families of chains built by recursion on the degree -/

section Recursion

variable {P Q : Type*} [Finite P] [Finite Q] {N : P → Q → Type*} [∀ x y, TopologicalSpace (N x y)]
  {k : Type*} [CommRing k] {deg : P → Q → ℤ}

/-- **Families of chains built one degree at a time.** Let `deg x y` be the cohomological degree
of the chain of the pair `(x, y)`, and let `V s x y c` be a condition on the chain `c` of `(x, y)`
which only depends on the chains of the family `s` at the pairs of larger degree. If it can be met
at `(x, y)` as soon as it holds at all the pairs of larger degree, some family of chains of these
degrees meets it everywhere. -/
theorem exists_forall_mem_cubicalChainGrading_of_forall_exists
    (V : (∀ x y, normalizedCubicalChainAlgebra (N x y) k) → ∀ x y,
      normalizedCubicalChainAlgebra (N x y) k → Prop)
    (hV : ∀ (s s' : ∀ x y, normalizedCubicalChainAlgebra (N x y) k) x y c,
      (∀ x y, s x y ∈ cubicalChainGrading (N x y) k (deg x y)) →
      (∀ x y, s' x y ∈ cubicalChainGrading (N x y) k (deg x y)) →
      (∀ x' y', deg x y < deg x' y' → s x' y' = s' x' y') → V s x y c → V s' x y c)
    (hex : ∀ (s : ∀ x y, normalizedCubicalChainAlgebra (N x y) k) x y,
      (∀ x y, s x y ∈ cubicalChainGrading (N x y) k (deg x y)) →
      (∀ x' y', deg x y < deg x' y' → V s x' y' (s x' y')) →
      ∃ c ∈ cubicalChainGrading (N x y) k (deg x y), V s x y c) :
    ∃ s : ∀ x y, normalizedCubicalChainAlgebra (N x y) k,
      (∀ x y, s x y ∈ cubicalChainGrading (N x y) k (deg x y)) ∧ ∀ x y, V s x y (s x y) := by
  -- Recursion along the relation `q` precedes `p` when `q` has the larger degree, which is
  -- well-founded on the finite type of pairs; the chains are taken in the graded pieces.
  let r : P × Q → P × Q → Prop := fun q p ↦ deg p.1 p.2 < deg q.1 q.2
  have : IsTrans (P × Q) r := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl r := ⟨fun _ ↦ lt_irrefl _⟩
  obtain ⟨G, hG⟩ := (Finite.wellFounded_of_trans_of_irrefl r).exists_forall_of_forall_exists
    (X := fun p ↦ cubicalChainGrading (N p.1 p.2) k (deg p.1 p.2))
    (fun G p c ↦ V (fun x y ↦ G (x, y)) p.1 p.2 c)
    (fun p _ G G' hGG' ↦ hV _ _ p.1 p.2 _ (fun x y ↦ (G (x, y)).property)
      (fun x y ↦ (G' (x, y)).property) fun x' y' h ↦ congrArg Subtype.val (hGG' (x', y') h))
    fun p G hG ↦ (hex _ p.1 p.2 (fun x y ↦ (G (x, y)).property) fun x' y' h ↦ hG (x', y') h).elim
      fun c hc ↦ ⟨⟨c, hc.1⟩, hc.2⟩
  exact ⟨fun x y ↦ G (x, y), fun x y ↦ (G (x, y)).property, fun x y ↦ hG (x, y)⟩

end Recursion

section Differential

variable (G : Type*) [TopologicalSpace G] (R : Type*) [CommRing R]

open NormalizedCubicalChain

/-- The boundary of the chains of dimension `n`, as a map into the graded algebra; it vanishes in
dimension `0`. -/
def cubicalChainBoundaryLof :
    ∀ n : ℕ, NormalizedCubicalChain G R n →ₗ[R] normalizedCubicalChainAlgebra G R
  | 0 => 0
  | k + 1 => (cubicalChainLof G R k).comp (boundary G R k)

/-- The differential of the algebra of cubical chains: the boundary, of cohomological degree
`+1`. -/
def cubicalChainDifferential :
    normalizedCubicalChainAlgebra G R →ₗ[R] normalizedCubicalChainAlgebra G R :=
  DirectSum.toModule R ℕ _ (cubicalChainBoundaryLof G R)

/-- The differential on the chains of a given dimension. -/
theorem cubicalChainDifferential_lof (n : ℕ) (y : NormalizedCubicalChain G R n) :
    cubicalChainDifferential G R (cubicalChainLof G R n y) = cubicalChainBoundaryLof G R n y :=
  DirectSum.toModule_lof R n y

/-- The differential vanishes on `0`-chains. -/
@[simp]
theorem cubicalChainDifferential_lof_zero (y : NormalizedCubicalChain G R 0) :
    cubicalChainDifferential G R (cubicalChainLof G R 0 y) = 0 := by
  rw [cubicalChainDifferential_lof]
  rfl

variable {G R} in
/-- The point chain `[g]` is a cycle. -/
@[simp]
theorem cubicalChainDifferential_cubicalChainPoint (g : G) :
    cubicalChainDifferential G R (cubicalChainPoint G R g) = 0 := by
  rw [cubicalChainPoint_def, cubicalChainDifferential_lof_zero]

/-- The differential on `(k + 1)`-chains is the boundary. -/
@[simp]
theorem cubicalChainDifferential_lof_succ (k : ℕ) (y : NormalizedCubicalChain G R (k + 1)) :
    cubicalChainDifferential G R (cubicalChainLof G R (k + 1) y) =
      cubicalChainLof G R k (boundary G R k y) := by
  rw [cubicalChainDifferential_lof]
  rfl

variable {G R} in
/-- The component of dimension `j` of the differential of an element of the algebra of cubical
chains is the boundary of its component of dimension `j + 1`. -/
@[simp]
theorem cubicalChainDifferential_apply (z : normalizedCubicalChainAlgebra G R) (j : ℕ) :
    cubicalChainDifferential G R z j = NormalizedCubicalChain.boundary G R j (z (j + 1)) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    cases n with
    | zero =>
      have h0 := cubicalChainDifferential_lof_zero G R y
      simp only [DirectSum.lof_eq_of] at h0
      rw [h0, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero j), map_zero, DirectSum.zero_apply]
    | succ i =>
      have h1 := cubicalChainDifferential_lof_succ G R i y
      simp only [DirectSum.lof_eq_of] at h1
      rw [h1]
      rcases eq_or_ne j i with rfl | hji
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hji, DirectSum.of_eq_of_ne _ _ _ (by omega : j + 1 ≠ i + 1),
          map_zero]
  | add z z' hz hz' => simp [hz, hz']

variable {G R} in
/-- The homogeneous components of a cycle of the algebra of cubical chains are cycles. -/
theorem cubicalChainDifferential_lof_apply_eq_zero {z : normalizedCubicalChainAlgebra G R}
    (hz : cubicalChainDifferential G R z = 0) (j : ℕ) :
    cubicalChainDifferential G R (cubicalChainLof G R j (z j)) = 0 := by
  cases j with
  | zero => exact cubicalChainDifferential_lof_zero _ _ _
  | succ i =>
    rw [cubicalChainDifferential_lof_succ, ← cubicalChainDifferential_apply, hz]
    simp

/-- The sign `(-1) ^ (-n)` acts on the graded algebra as `(-1) ^ n ∈ R`. -/
theorem negOnePow_neg_natCast_smul (n : ℕ) (x : normalizedCubicalChainAlgebra G R) :
    (-(n : ℤ)).negOnePow • x = (-1 : R) ^ n • x := by
  have h : (((-(n : ℤ)).negOnePow : ℤ) : R) = (-1 : R) ^ n := by
    rw [Int.negOnePow_neg]
    exact Int.cast_negOnePow_natCast R n
  calc (-(n : ℤ)).negOnePow • x = ((-(n : ℤ)).negOnePow : ℤ) • x := Units.smul_def _ _
    _ = (((-(n : ℤ)).negOnePow : ℤ) : R) • x := (Int.cast_smul_eq_zsmul R _ x).symm
    _ = (-1 : R) ^ n • x := congrArg (· • x) h

/-- The differential raises the cohomological degree by one. -/
theorem cubicalChainDifferential_mem {i : ℤ} {x : normalizedCubicalChainAlgebra G R}
    (hx : x ∈ cubicalChainGrading G R i) :
    cubicalChainDifferential G R x ∈ cubicalChainGrading G R (i + 1) := by
  rcases (mem_cubicalChainGrading_iff G R).1 hx with rfl | ⟨n, y, hn, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  rcases n with _ | k
  · rw [cubicalChainDifferential_lof_zero]
    exact zero_mem _
  · rw [cubicalChainDifferential_lof_succ]
    exact (mem_cubicalChainGrading_iff G R).2 (Or.inr ⟨k, _, by push_cast at hn; omega, rfl⟩)

/-- The differential of a chain of nonnegative cohomological degree vanishes. -/
theorem cubicalChainDifferential_eq_zero_of_nonneg {i : ℤ} (hi : 0 ≤ i)
    {x : normalizedCubicalChainAlgebra G R} (hx : x ∈ cubicalChainGrading G R i) :
    cubicalChainDifferential G R x = 0 :=
  eq_zero_of_mem_cubicalChainGrading_of_pos G R (by omega) (cubicalChainDifferential_mem G R hx)

/-- The differential squares to zero. -/
@[simp]
theorem cubicalChainDifferential_cubicalChainDifferential
    (x : normalizedCubicalChainAlgebra G R) :
    cubicalChainDifferential G R (cubicalChainDifferential G R x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    rw [← DirectSum.lof_eq_of R]
    rcases n with _ | k
    · rw [cubicalChainDifferential_lof_zero, map_zero]
    rw [cubicalChainDifferential_lof_succ]
    rcases k with _ | j
    · rw [cubicalChainDifferential_lof_zero]
    · rw [cubicalChainDifferential_lof_succ, ← LinearMap.comp_apply (boundary G R j),
        boundary_boundary, LinearMap.zero_apply, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

section SumMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The **push-forward** `f_* : ⨁ n, C^□_n(X; R) → ⨁ n, C^□_n(Y; R)` along a continuous map,
dimension by dimension. -/
def cubicalChainSumMap (f : C(X, Y)) :
    normalizedCubicalChainAlgebra X R →ₗ[R] normalizedCubicalChainAlgebra Y R :=
  DirectSum.lmap fun n ↦ map R f n

variable {R}

/-- The push-forward on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainSumMap_lof (f : C(X, Y)) {n : ℕ} (c : NormalizedCubicalChain X R n) :
    cubicalChainSumMap R f (cubicalChainLof X R n c) = cubicalChainLof Y R n (map R f n c) :=
  DirectSum.lmap_lof _ n c

/-- The dimension `n` component of a push-forward is the push-forward of the component. -/
theorem cubicalChainSumMap_apply (f : C(X, Y)) (x : normalizedCubicalChainAlgebra X R) (n : ℕ) :
    cubicalChainSumMap R f x n = map R f n (x n) :=
  DirectSum.lmap_apply _ x n

/-- The coefficient of the image `f x` of a point in the `0`-chain of a push-forward along an
injective map is the coefficient of `x`. -/
theorem zeroEquiv_cubicalChainSumMap_apply_of_injective {f : C(X, Y)} (hf : Function.Injective f)
    (a : normalizedCubicalChainAlgebra X R) (x : X) :
    NormalizedCubicalChain.zeroEquiv Y R (cubicalChainSumMap R f a 0) (f x) =
      NormalizedCubicalChain.zeroEquiv X R (a 0) x := by
  rw [cubicalChainSumMap_apply, NormalizedCubicalChain.zeroEquiv_map]
  exact Finsupp.mapDomain_apply_of_injective hf _ x

/-- The coefficient of a point in the `0`-chain of a multiple. -/
theorem zeroEquiv_smul_apply_zero (r : R) (a : normalizedCubicalChainAlgebra X R) (x : X) :
    NormalizedCubicalChain.zeroEquiv X R ((r • a) 0) x =
      r * NormalizedCubicalChain.zeroEquiv X R (a 0) x := by
  rw [DirectSum.smul_apply, map_smul, _root_.smul_apply, smul_eq_mul]

/-- The push-forward along an injective map is injective. -/
theorem cubicalChainSumMap_injective {f : C(X, Y)} (hf : Function.Injective f) :
    Function.Injective (cubicalChainSumMap R f) :=
  (DirectSum.lmap_injective _).2 fun n ↦ NormalizedCubicalChain.map_injective R f hf n

/-- The push-forward along the identity is the identity. -/
@[simp]
theorem cubicalChainSumMap_id : cubicalChainSumMap R (ContinuousMap.id X) = LinearMap.id :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun c ↦ by
    rw [LinearMap.comp_apply, cubicalChainSumMap_lof, NormalizedCubicalChain.map_id]
    rfl

/-- The push-forward along a composite is the composite of the push-forwards. -/
theorem cubicalChainSumMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    cubicalChainSumMap R (g.comp f) = cubicalChainSumMap R g ∘ₗ cubicalChainSumMap R f :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun c ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, cubicalChainSumMap_lof,
      cubicalChainSumMap_lof, cubicalChainSumMap_lof, NormalizedCubicalChain.map_comp,
      LinearMap.comp_apply]

/-- The push-forward sends the point chain `[x]` to `[f x]`. -/
@[simp]
theorem cubicalChainSumMap_cubicalChainPoint (f : C(X, Y)) (x : X) :
    cubicalChainSumMap R f (cubicalChainPoint X R x) = cubicalChainPoint Y R (f x) := by
  rw [cubicalChainPoint_def, cubicalChainPoint_def, cubicalChainSumMap_lof, map_ofCube,
    SingularCube.comp_point]

/-- The push-forward preserves the cohomological degree. -/
theorem cubicalChainSumMap_mem (f : C(X, Y)) {i : ℤ} {a : normalizedCubicalChainAlgebra X R}
    (ha : a ∈ cubicalChainGrading X R i) :
    cubicalChainSumMap R f a ∈ cubicalChainGrading Y R i := by
  rcases (mem_cubicalChainGrading_iff X R).1 ha with rfl | ⟨n, c, hn, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · exact (mem_cubicalChainGrading_iff Y R).2
      (Or.inr ⟨n, _, hn, (cubicalChainSumMap_lof f c).symm⟩)

/-- **The push-forward is a chain map**: it commutes with the boundary. -/
theorem cubicalChainDifferential_cubicalChainSumMap (f : C(X, Y))
    (a : normalizedCubicalChainAlgebra X R) :
    cubicalChainDifferential Y R (cubicalChainSumMap R f a) =
      cubicalChainSumMap R f (cubicalChainDifferential X R a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => rw [map_add, map_add, ha, ha', map_add, map_add]
  | of n c =>
    rw [← DirectSum.lof_eq_of R, cubicalChainSumMap_lof]
    rcases n with _ | k
    · rw [cubicalChainDifferential_lof_zero, cubicalChainDifferential_lof_zero, map_zero]
    · rw [cubicalChainDifferential_lof_succ, cubicalChainDifferential_lof_succ,
        cubicalChainSumMap_lof, ← LinearMap.comp_apply (map R f k), map_boundary,
        LinearMap.comp_apply]

end SumMap

variable [Monoid G] [ContinuousMul G]

/-- The graded Leibniz rule on homogeneous chains. -/
theorem cubicalChainDifferential_lof_mul_lof {m q : ℕ} (y : NormalizedCubicalChain G R m)
    (z : NormalizedCubicalChain G R q) :
    cubicalChainDifferential G R (cubicalChainLof G R m y * cubicalChainLof G R q z) =
      cubicalChainDifferential G R (cubicalChainLof G R m y) * cubicalChainLof G R q z +
        (-(m : ℤ)).negOnePow •
          (cubicalChainLof G R m y * cubicalChainDifferential G R (cubicalChainLof G R q z)) := by
  rw [cubicalChainLof_mul, negOnePow_neg_natCast_smul]
  have h0 : ∀ n : ℕ, ((-1 : R) ^ n) • (0 : normalizedCubicalChainAlgebra G R) = 0 :=
    fun n ↦ smul_zero (M := R) (A := normalizedCubicalChainAlgebra G R) _
  -- In each case the dimension of the product reduces definitionally to `0` or to a successor,
  -- so the differential is computed by `cubicalChainDifferential_lof_zero` or `_succ`.
  rcases m with _ | k <;> rcases q with _ | j
  · rw [cubicalChainDifferential_lof_zero, cubicalChainDifferential_lof_zero,
      cubicalChainDifferential_lof_zero, zero_mul, mul_zero, h0, zero_add]
  · have hL : cubicalChainDifferential G R
        (cubicalChainLof G R (0 + (j + 1)) (mul G R 0 (j + 1) y z)) =
          cubicalChainLof G R (0 + j) (mul G R 0 j y (boundary G R j z)) := by
      refine (cubicalChainDifferential_lof_succ G R (0 + j) (mul G R 0 (j + 1) y z)).trans ?_
      congr 1
      apply cast_injective R (Nat.zero_add j)
      exact (boundary_cast R (Nat.zero_add j) (mul G R 0 (j + 1) y z)).symm.trans
        (boundary_mul_zero_left y z)
    rw [hL, cubicalChainDifferential_lof_zero, cubicalChainDifferential_lof_succ,
      cubicalChainLof_mul, zero_mul, zero_add (M := normalizedCubicalChainAlgebra G R), pow_zero]
    exact (one_smul R
      (cubicalChainLof G R (0 + j) (mul G R 0 j y (boundary G R j z)))).symm
  · refine (cubicalChainDifferential_lof_succ G R k (mul G R (k + 1) 0 y z)).trans ?_
    rw [boundary_mul_zero_right, cubicalChainDifferential_lof_succ,
      cubicalChainDifferential_lof_zero, mul_zero, cubicalChainLof_mul, h0,
      add_zero (M := normalizedCubicalChainAlgebra G R)]
    rfl
  · refine (cubicalChainDifferential_lof_succ G R (k + 1 + j)
      (mul G R (k + 1) (j + 1) y z)).trans ?_
    have h' : k + 1 + j = k + j + 1 := by omega
    have e : cast R h' (boundary G R (k + 1 + j) (mul G R (k + 1) (j + 1) y z)) =
        mul G R k (j + 1) (boundary G R k y) z +
          (-1 : R) ^ (k + 1) • cast R h' (mul G R (k + 1) j y (boundary G R j z)) :=
      (boundary_cast R h' (mul G R (k + 1) (j + 1) y z)).symm.trans (boundary_mul y z)
    rw [cubicalChainDifferential_lof_succ, cubicalChainDifferential_lof_succ, cubicalChainLof_mul,
      cubicalChainLof_mul, ← cubicalChainLof_cast G R h', e, map_add, map_smul,
      cubicalChainLof_cast]
    rfl

/-- **The normalized cubical chains of a topological monoid form a differential graded algebra**:
`⨁ n, C^□_n(G; R)` with the Pontryagin product, `C^□_n` in cohomological degree `-n`, and the
boundary as differential. -/
theorem cubicalChain_isDGAlgebra :
    IsDGAlgebra (R := R) (A := normalizedCubicalChainAlgebra G R) (cubicalChainGrading G R)
      (cubicalChainDifferential G R) where
  map_mem := fun ha ↦ cubicalChainDifferential_mem G R ha
  sq_zero := cubicalChainDifferential_cubicalChainDifferential G R
  leibniz := fun {p} {a} ha b ↦ by
    rcases (mem_cubicalChainGrading_iff G R).1 ha with rfl | ⟨m, y, hm, rfl⟩
    · simp
    obtain rfl : p = -(m : ℤ) := by omega
    induction b using DirectSum.induction_on with
    | zero => simp
    | of q z =>
      rw [← DirectSum.lof_eq_of R]
      exact cubicalChainDifferential_lof_mul_lof G R y z
    | add b b' hb hb' =>
      rw [mul_add, map_add, hb, hb', map_add, mul_add, mul_add, smul_add]
      abel

variable {G R} in
/-- The difference `[g] - 1` of a point chain and the unit is a cycle. -/
theorem cubicalChainDifferential_cubicalChainPoint_sub_one (g : G) :
    cubicalChainDifferential G R (cubicalChainPoint G R g - 1) = 0 := by
  simp [(cubicalChain_isDGAlgebra G R).map_one_eq_zero]

end Differential

section ChainComplex

variable {G R : Type u} [TopologicalSpace G] [CommRing R]

/-- A chain is a cycle of the normalized cubical chain complex exactly when its image in the
direct sum has zero differential. -/
theorem normalizedCubicalChainComplex_d_eq_zero_iff {n : ℕ} (a : NormalizedCubicalChain G R n) :
    ((normalizedCubicalChainComplex R).obj (TopCat.of G)).d n (n - 1) a = 0 ↔
      cubicalChainDifferential G R (cubicalChainLof G R n a) = 0 := by
  rcases n with _ | n
  · rw [HomologicalComplex.shape _ 0 (0 - 1) (by simp), cubicalChainDifferential_lof_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [Nat.add_sub_cancel, normalizedCubicalChainComplex_obj_d_apply,
      cubicalChainDifferential_lof_succ]
    refine ⟨fun h ↦ by rw [h]; exact map_zero _, fun h ↦ ?_⟩
    exact DirectSum.of_injective (β := fun n ↦ NormalizedCubicalChain G R n) n
      (h.trans (map_zero _).symm)

/-- **Nonzero homology needs nonzero chains.** If the normalized cubical chain complex of `G` has
nonzero homology in dimension `d`, then the cubical chains have a nonzero element of cohomological
degree `-d`. -/
theorem cubicalChainGrading_ne_bot_of_not_isZero_homology (d : ℕ)
    (h : ¬ CategoryTheory.Limits.IsZero
      (((normalizedCubicalChainComplex R).obj (TopCat.of G)).homology d)) :
    cubicalChainGrading G R (-(d : ℤ)) ≠ ⊥ := by
  intro hbot
  -- Every chain of dimension `d` vanishes, since its image in the direct sum does.
  have : Subsingleton (NormalizedCubicalChain G R d) := by
    refine ⟨fun y y' ↦ DirectSum.of_injective (β := fun i ↦ NormalizedCubicalChain G R i) d ?_⟩
    have hy := cubicalChainLof_mem G R y
    have hy' := cubicalChainLof_mem G R y'
    rw [hbot, Submodule.mem_bot, cubicalChainLof, DirectSum.lof_eq_of] at hy hy'
    exact hy.trans hy'.symm
  exact h (CategoryTheory.ShortComplex.isZero_homology_of_isZero_X₂ _
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of R (NormalizedCubicalChain G R d))))

end ChainComplex

end TauCeti

end
