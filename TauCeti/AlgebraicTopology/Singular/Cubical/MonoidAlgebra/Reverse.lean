/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Reverse
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Bimodule
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Hom
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.InternalGrading
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Opposite
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Opposite

/-!
# Anti-homomorphisms of monoids and the graded opposite of their chain algebras

Let `φ : G → G'` be a continuous anti-homomorphism of topological monoids, `φ (g * h) = φ h * φ g`,
bundled as a continuous monoid homomorphism `G →ₜ* G'ᵐᵒᵖ`. Pushing chains forward along `φ` does
not reverse the Pontryagin product of cubical chains: `φ ∘ (c · d)` is `φ ∘ d · φ ∘ c` only up to
the permutation of the coordinates of the cube that exchanges the two blocks. Composing with the
signed reversal of the coordinates (`TauCeti.NormalizedCubicalChain.reverse`), which reverses cross
products with the Koszul sign `(-1) ^ (p * q)`, repairs this exactly
(`TauCeti.NormalizedCubicalChain.map_reverse_mul`):

`φ_* (reverse (a · b)) = (-1) ^ (p * q) • φ_* (reverse b) · φ_* (reverse a)`.

This is the multiplication of the Koszul-signed graded opposite of `C^□_*(G'; R)`
(`TauCeti.GradedOpposite`). So `a ↦ op (φ_* (reverse a))` is a morphism of differential graded
algebras

`C^□_*(G; R) → C^□_*(G'; R)ᵒᵖ`

(`TauCeti.cubicalChainReverseDGAlgHom`), the signed reversal being a chain map. Read out of the
graded opposite, `op a ↦ φ_* (reverse a)` is likewise a morphism of differential graded algebras
`C^□_*(G; R)ᵒᵖ → C^□_*(G'; R)` (`TauCeti.cubicalChainOpReverseDGAlgHom`, an instance of
`TauCeti.DGAlgHom.unopGradedOpposite`): the Koszul signs of the two graded opposite products
cancel. It carries twisting cocycles with values in `C^□_*(G; R)ᵒᵖ`
to twisting cocycles with values in `C^□_*(G'; R)`. The graded opposite is taken for the
cohomological grading of the cubical chains, read as an internal grading
(`TauCeti.cubicalChainInternalGrading`).

For a monoid with an involutive anti-automorphism `φ`, such as the Moore loops with their
reversal, the two morphisms are mutually inverse
(`TauCeti.cubicalChainOpReverseDGAlgHom_cubicalChainReverseDGAlgHom`,
`TauCeti.cubicalChainReverseDGAlgHom_cubicalChainOpReverseDGAlgHom`): `φ` identifies `C^□_*(G; R)`
with its graded opposite.

## Main definitions

* `TauCeti.cubicalChainReverseDGAlgHom R φ`: the morphism of DG algebras
  `C^□_*(G; R) → C^□_*(G'; R)ᵒᵖ` induced by a continuous anti-homomorphism `φ`.
* `TauCeti.cubicalChainOpReverseDGAlgHom R φ`: the morphism of DG algebras
  `C^□_*(G; R)ᵒᵖ → C^□_*(G'; R)` induced by `φ`.
* `TauCeti.cubicalChainSumReverse X R`: the signed reversal of the coordinates on the direct sum
  `⨁ n, C^□_n(X; R)` of the chains of a space.

## Main results

* `TauCeti.NormalizedCubicalChain.map_reverse_leftAct`: pushed forward along a map turning a left
  action into a right action, the signed reversal exchanges the two actions with the Koszul sign.
* `TauCeti.NormalizedCubicalChain.map_reverse_mul`: the pushed-forward signed reversal reverses
  the Pontryagin product with the Koszul sign.
* `TauCeti.cubicalChainDifferential_cubicalChainSumReverse`,
  `TauCeti.cubicalChainSumMap_cubicalChainSumReverse`: the signed reversal of the direct sum is a
  chain map, natural in the space.
* `TauCeti.cubicalChainReverseDGAlgHom_lof`: the morphism on a chain of dimension `n`.
* `TauCeti.unop_cubicalChainReverseDGAlgHom`: read out of the graded opposite, it is the
  push-forward along `φ` of the signed reversal.
* `TauCeti.cubicalChainReverseDGAlgHom_cubicalChainPoint`: it sends `[g]` to `op [φ g]`.
* `TauCeti.cubicalChainReverseDGAlgHom_cubicalChainDGAlgHom`: it is natural in continuous monoid
  homomorphisms intertwining the anti-homomorphisms.
* `TauCeti.cubicalChainOpReverseDGAlgHom_op`: the morphism out of the graded opposite on `op a`.
* `TauCeti.cubicalChainOpReverseDGAlgHom_cubicalChainReverseDGAlgHom`,
  `TauCeti.cubicalChainReverseDGAlgHom_cubicalChainOpReverseDGAlgHom`: for an involutive
  anti-automorphism the two morphisms are mutually inverse.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.1, for the graded
  opposite.
-/

public section

noncomputable section

open DirectSum

namespace TauCeti

namespace NormalizedCubicalChain

section LeftAct

variable {G G' Y Y' : Type*} [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace Y]
  [TopologicalSpace Y'] {R : Type*} [CommRing R]

/-- **Reversal exchanges a left action with a right action.** Let `f : Y → Y'` and `φ : G → G'` turn
the left action of `G` on `Y` into the right action of `G'` on `Y'`. Then pushing forward along `f`
the signed reversal of `a · c`, for a `p`-chain `a` of `G` and a `q`-chain `c` of `Y`, gives
`(-1) ^ (p * q)` times the product of the reversed push-forwards in the other order. -/
theorem map_reverse_leftAct [SMul G Y] [ContinuousSMul G Y] [SMul G'ᵐᵒᵖ Y']
    [ContinuousSMul G'ᵐᵒᵖ Y'] (f : C(Y, Y')) (φ : C(G, G'))
    (hf : ∀ (g : G) (y : Y), f (g • y) = MulOpposite.op (φ g) • f y) {p q : ℕ}
    (a : NormalizedCubicalChain G R p) (c : NormalizedCubicalChain Y R q) :
    map R f (p + q) (reverse Y R (p + q) (leftAct G Y R p q a c)) =
      (-1 : R) ^ (p * q) • cast R (Nat.add_comm q p)
        (act Y' G' R q p (map R f q (reverse Y R q c)) (map R φ p (reverse G R p a))) := by
  -- `f (g • y) = op (φ g) • f y`: the action followed by `f` is the exchange of the factors,
  -- followed by `f × φ` and the right action.
  have key : (f.comp (leftActMap G Y)).comp (Homeomorph.prodComm Y G).toContinuousMap =
      (actMap Y' G').comp (f.prodMap φ) := by
    ext x
    simp [hf]
  rw [leftAct_def, ← map_reverse, map_map, reverse_crossProduct, map_smul, map_map, key, map_comp,
    LinearMap.comp_apply, map_cast, map_crossProduct, act_def, map_cast]

end LeftAct

end NormalizedCubicalChain

variable {G G' : Type*} [Monoid G] [TopologicalSpace G] [Monoid G'] [TopologicalSpace G']
  {R : Type*} [CommRing R]

variable [ContinuousMul G] [ContinuousMul G']

namespace NormalizedCubicalChain

/-- **Pushing the signed reversal forward along an anti-homomorphism reverses products**: for a
`p`-chain `a` and a `q`-chain `b` of `G` and a continuous anti-homomorphism `φ : G → G'`,
`φ_* (reverse (a · b)) = (-1) ^ (p * q) • φ_* (reverse b) · φ_* (reverse a)`, after the
reindexing `q + p = p + q`. -/
theorem map_reverse_mul (φ : G →ₜ* G'ᵐᵒᵖ) {p q : ℕ} (a : NormalizedCubicalChain G R p)
    (b : NormalizedCubicalChain G R q) :
    map R φ.unopContinuousMap (p + q) (reverse G R (p + q) (mul G R p q a b)) =
      (-1 : R) ^ (p * q) • cast R (Nat.add_comm q p)
        (mul G' R q p (map R φ.unopContinuousMap q (reverse G R q b))
          (map R φ.unopContinuousMap p (reverse G R p a))) := by
  -- `φ (g * h) = φ h * φ g`: `φ` turns left multiplication into right multiplication.
  rw [← leftAct_eq_mul, map_reverse_leftAct φ.unopContinuousMap φ.unopContinuousMap
    (fun g h ↦ by simp [MulOpposite.unop_mul]), act_eq_mul]

end NormalizedCubicalChain

open NormalizedCubicalChain

/-! ### The signed reversal on the direct sum of chains -/

section SumReverse

/-- The **signed reversal** of the coordinates on the direct sum `⨁ n, C^□_n(X; R)`, dimension by
dimension: a cube `c` of dimension `n` goes to `(-1) ^ (n choose 2) • reverse c`. -/
def cubicalChainSumReverse (X : Type*) [TopologicalSpace X] (R : Type*) [CommRing R] :
    normalizedCubicalChainAlgebra X R →ₗ[R] normalizedCubicalChainAlgebra X R :=
  DirectSum.lmap fun n ↦ reverse X R n

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The signed reversal on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainSumReverse_lof {n : ℕ} (c : NormalizedCubicalChain X R n) :
    cubicalChainSumReverse X R (cubicalChainLof X R n c) =
      cubicalChainLof X R n (reverse X R n c) :=
  DirectSum.lmap_lof _ n c

/-- The dimension `n` component of the signed reversal is the signed reversal of the component. -/
@[simp]
theorem cubicalChainSumReverse_apply (a : normalizedCubicalChainAlgebra X R) (n : ℕ) :
    cubicalChainSumReverse X R a n = reverse X R n (a n) :=
  DirectSum.lmap_apply _ a n

/-- **The signed reversal is an involution** on the direct sum. -/
@[simp]
theorem cubicalChainSumReverse_cubicalChainSumReverse (a : normalizedCubicalChainAlgebra X R) :
    cubicalChainSumReverse X R (cubicalChainSumReverse X R a) = a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n c => rw [← DirectSum.lof_eq_of R, cubicalChainSumReverse_lof, cubicalChainSumReverse_lof,
      reverse_reverse]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The signed reversal preserves the cohomological degree. -/
theorem cubicalChainSumReverse_mem {i : ℤ} {a : normalizedCubicalChainAlgebra X R}
    (ha : a ∈ cubicalChainGrading X R i) :
    cubicalChainSumReverse X R a ∈ cubicalChainGrading X R i := by
  rcases (mem_cubicalChainGrading_iff X R).1 ha with rfl | ⟨n, c, hn, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · exact (mem_cubicalChainGrading_iff X R).2
      (Or.inr ⟨n, _, hn, (cubicalChainSumReverse_lof c).symm⟩)

/-- **The signed reversal is natural** in the space. -/
theorem cubicalChainSumMap_cubicalChainSumReverse (f : C(X, Y))
    (a : normalizedCubicalChainAlgebra X R) :
    cubicalChainSumMap R f (cubicalChainSumReverse X R a) =
      cubicalChainSumReverse Y R (cubicalChainSumMap R f a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n c => rw [← DirectSum.lof_eq_of R, cubicalChainSumReverse_lof, cubicalChainSumMap_lof,
      cubicalChainSumMap_lof, cubicalChainSumReverse_lof, map_reverse]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- **The signed reversal is a chain map** on the direct sum. -/
theorem cubicalChainDifferential_cubicalChainSumReverse (a : normalizedCubicalChainAlgebra X R) :
    cubicalChainDifferential X R (cubicalChainSumReverse X R a) =
      cubicalChainSumReverse X R (cubicalChainDifferential X R a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n c =>
    rw [← DirectSum.lof_eq_of R, cubicalChainSumReverse_lof]
    cases n with
    | zero => rw [cubicalChainDifferential_lof_zero, cubicalChainDifferential_lof_zero, map_zero]
    | succ k => rw [cubicalChainDifferential_lof_succ, cubicalChainDifferential_lof_succ,
        cubicalChainSumReverse_lof, boundary_reverse]
  | add a b ha hb => simp only [map_add, ha, hb]

end SumReverse

section AlgHom

variable (R) in
/-- The algebra homomorphism `C^□_*(G; R) → C^□_*(G'; R)ᵒᵖ` induced by a continuous
anti-homomorphism `φ`: a chain `a` of dimension `n` goes to `op (φ_* (reverse a))`. -/
def cubicalChainReverseAlgHom (φ : G →ₜ* G'ᵐᵒᵖ) :
    normalizedCubicalChainAlgebra G R →ₐ[R] GradedOpposite (cubicalChainInternalGrading G' R) :=
  DirectSum.toAlgebra R _
    (fun n ↦ (GradedOpposite.opLinearEquiv (cubicalChainInternalGrading G' R)).toLinearMap ∘ₗ
      cubicalChainLof G' R n ∘ₗ map R φ.unopContinuousMap n ∘ₗ reverse G R n)
    (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        GradedOpposite.opLinearEquiv_apply, gOne_one, reverse_zero, LinearMap.id_apply,
        NormalizedCubicalChain.one_def, map_ofCube, SingularCube.comp_point,
        ContinuousMonoidHom.unopContinuousMap_apply, _root_.map_one, MulOpposite.unop_one]
      rw [← NormalizedCubicalChain.one_def, cubicalChainLof_one, GradedOpposite.op_one])
    (fun {p q} a b ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        GradedOpposite.opLinearEquiv_apply, gMul_mul]
      rw [GradedOpposite.op_mul _ (cubicalChainLof_mem G' R _) (cubicalChainLof_mem G' R _),
        map_reverse_mul, map_smul, cubicalChainLof_cast, ← cubicalChainLof_mul,
        GradedOpposite.op_smul]
      -- The Koszul sign `(-1) ^ (p * q)` of the reversal is that of the graded opposite.
      rw [neg_mul_neg, ← Nat.cast_mul, Units.smul_def, ← Int.cast_smul_eq_zsmul R,
        Int.cast_negOnePow_natCast])

/-- The induced algebra homomorphism on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainReverseAlgHom_lof (φ : G →ₜ* G'ᵐᵒᵖ) (n : ℕ)
    (y : NormalizedCubicalChain G R n) :
    cubicalChainReverseAlgHom R φ (cubicalChainLof G R n y) =
      GradedOpposite.op (cubicalChainInternalGrading G' R)
        (cubicalChainLof G' R n (map R φ.unopContinuousMap n (reverse G R n y))) := by
  rw [lof_eq_of, cubicalChainReverseAlgHom, toAlgebra_apply]
  -- The summands carry an explicitly supplied additive structure, so `toSemiring_of` matches
  -- only up to unfolding instances and is applied rather than rewritten with.
  refine (toSemiring_of (R := GradedOpposite (cubicalChainInternalGrading G' R))
    _ _ _ n y).trans ?_
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_toLinearMap, GradedOpposite.opLinearEquiv_apply]

/-- The induced algebra homomorphism preserves the cohomological degree. -/
theorem cubicalChainReverseAlgHom_mem (φ : G →ₜ* G'ᵐᵒᵖ) {i : ℤ}
    {a : normalizedCubicalChainAlgebra G R} (ha : a ∈ cubicalChainGrading G R i) :
    cubicalChainReverseAlgHom R φ a ∈
      (GradedOpposite.grading (cubicalChainInternalGrading G' R)).piece i := by
  rcases (mem_cubicalChainGrading_iff G R).1 ha with rfl | ⟨n, y, hn, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · obtain rfl : i = -n := by omega
    rw [cubicalChainReverseAlgHom_lof, GradedOpposite.op_mem_piece_iff]
    exact cubicalChainLof_mem G' R _

/-- The induced algebra homomorphism commutes with the differentials: the signed reversal is a
chain map. -/
theorem differential_cubicalChainReverseAlgHom (φ : G →ₜ* G'ᵐᵒᵖ)
    (a : normalizedCubicalChainAlgebra G R) :
    GradedOpposite.differential (cubicalChainInternalGrading G' R) (cubicalChainDifferential G' R)
        (cubicalChainReverseAlgHom R φ a) =
      cubicalChainReverseAlgHom R φ (cubicalChainDifferential G R a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    rw [← DirectSum.lof_eq_of R, cubicalChainReverseAlgHom_lof, GradedOpposite.differential_op]
    cases n with
    | zero => simp
    | succ k =>
      rw [cubicalChainDifferential_lof_succ, cubicalChainDifferential_lof_succ,
        cubicalChainReverseAlgHom_lof, ← boundary_reverse, map_boundary_apply]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]

variable (R) in
/-- **The morphism of DG algebras** `C^□_*(G; R) → C^□_*(G'; R)ᵒᵖ` induced by a continuous
anti-homomorphism `φ : G → G'`: a chain `a` of dimension `n` goes to `op (φ_* (reverse a))`, where
`reverse` is the signed reversal of the coordinates of the cubes. -/
def cubicalChainReverseDGAlgHom (φ : G →ₜ* G'ᵐᵒᵖ) :
    DGAlgHom (cubicalChain_isDGAlgebra G R)
      (cubicalChainInternalGrading_isDGAlgebra G' R).gradedOpposite where
  toAlgHom := cubicalChainReverseAlgHom R φ
  map_mem := cubicalChainReverseAlgHom_mem φ
  map_d' := differential_cubicalChainReverseAlgHom φ

/-- The induced DG algebra morphism on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainReverseDGAlgHom_lof (φ : G →ₜ* G'ᵐᵒᵖ) (n : ℕ)
    (y : NormalizedCubicalChain G R n) :
    cubicalChainReverseDGAlgHom R φ (cubicalChainLof G R n y) =
      GradedOpposite.op (cubicalChainInternalGrading G' R)
        (cubicalChainLof G' R n (map R φ.unopContinuousMap n (reverse G R n y))) :=
  cubicalChainReverseAlgHom_lof φ n y

/-- The induced DG algebra morphism sends the point chain `[g]` to `op [φ g]`. -/
@[simp]
theorem cubicalChainReverseDGAlgHom_cubicalChainPoint (φ : G →ₜ* G'ᵐᵒᵖ) (g : G) :
    cubicalChainReverseDGAlgHom R φ (cubicalChainPoint G R g) =
      GradedOpposite.op (cubicalChainInternalGrading G' R)
        (cubicalChainPoint G' R (φ g).unop) := by
  rw [cubicalChainPoint_def, cubicalChainReverseDGAlgHom_lof, reverse_zero, LinearMap.id_apply,
    map_ofCube, SingularCube.comp_point, ContinuousMonoidHom.unopContinuousMap_apply,
    cubicalChainPoint_def]

/-- **The induced DG algebra morphism is natural**: if continuous monoid homomorphisms
`ψ : G → H` and `ψ' : G' → H'` intertwine the anti-homomorphisms `φ : G → G'` and
`φ' : H → H'`, then `C^□_*(φ')` after `C^□_*(ψ)` is `C^□_*(ψ')` after `C^□_*(φ)`, read through the
graded opposites. -/
theorem cubicalChainReverseDGAlgHom_cubicalChainDGAlgHom {H H' : Type*} [Monoid H]
    [TopologicalSpace H] [ContinuousMul H] [Monoid H'] [TopologicalSpace H'] [ContinuousMul H']
    {φ : G →ₜ* G'ᵐᵒᵖ} {φ' : H →ₜ* H'ᵐᵒᵖ} {ψ : G →ₜ* H} {ψ' : G' →ₜ* H'}
    (h : φ'.unopContinuousMap.comp ψ.toContinuousMap = ψ'.toContinuousMap.comp φ.unopContinuousMap)
    (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainReverseDGAlgHom R φ' (cubicalChainDGAlgHom R ψ a) =
      GradedOpposite.op (cubicalChainInternalGrading H' R)
        (cubicalChainDGAlgHom R ψ' (GradedOpposite.unop (cubicalChainInternalGrading G' R)
          (cubicalChainReverseDGAlgHom R φ a))) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    rw [← DirectSum.lof_eq_of R]
    simp only [cubicalChainDGAlgHom_lof, cubicalChainReverseDGAlgHom_lof, GradedOpposite.unop_op,
      ← map_reverse, map_map, h]
  | add a c ha hc =>
    rw [map_add, map_add, ha, hc, map_add, GradedOpposite.unop_add, map_add, GradedOpposite.op_add]

variable (R) in
/-- **The morphism of DG algebras** `C^□_*(G; R)ᵒᵖ → C^□_*(G'; R)` induced by a continuous
anti-homomorphism `φ : G → G'`: `op a` goes to `φ_* (reverse a)`. It carries twisting cocycles with
values in `C^□_*(G; R)ᵒᵖ` to twisting cocycles with values in `C^□_*(G'; R)`. -/
def cubicalChainOpReverseDGAlgHom (φ : G →ₜ* G'ᵐᵒᵖ) :
    DGAlgHom (cubicalChainInternalGrading_isDGAlgebra G R).gradedOpposite
      (cubicalChain_isDGAlgebra G' R) :=
  DGAlgHom.unopGradedOpposite (hA := cubicalChainInternalGrading_isDGAlgebra G R)
    (cubicalChainInternalGrading_isDGAlgebra G' R) (cubicalChainReverseDGAlgHom R φ)

/-- The induced DG algebra morphism out of the graded opposite on `op a`. -/
@[simp]
theorem cubicalChainOpReverseDGAlgHom_op (φ : G →ₜ* G'ᵐᵒᵖ)
    (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainOpReverseDGAlgHom R φ (GradedOpposite.op (cubicalChainInternalGrading G R) a) =
      GradedOpposite.unop (cubicalChainInternalGrading G' R) (cubicalChainReverseDGAlgHom R φ a) :=
  DGAlgHom.unopGradedOpposite_op (hA := cubicalChainInternalGrading_isDGAlgebra G R) _ a

/-- **An involutive anti-automorphism induces an involution.** If `φ : G → G` is a continuous
anti-homomorphism with `φ (φ g) = g`, then applying `unop ∘ φ_* ∘ reverse` twice is the identity
of `C^□_*(G; R)`. -/
theorem unop_cubicalChainReverseDGAlgHom_unop_cubicalChainReverseDGAlgHom
    (φ : G →ₜ* Gᵐᵒᵖ) (hφ : ∀ g, (φ (φ g).unop).unop = g) (a : normalizedCubicalChainAlgebra G R) :
    GradedOpposite.unop (cubicalChainInternalGrading G R) (cubicalChainReverseDGAlgHom R φ
      (GradedOpposite.unop (cubicalChainInternalGrading G R) (cubicalChainReverseDGAlgHom R φ a))) =
      a := by
  have hφφ : φ.unopContinuousMap.comp φ.unopContinuousMap = ContinuousMap.id G := by
    ext g
    simpa using hφ g
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    rw [← DirectSum.lof_eq_of R]
    simp only [cubicalChainReverseDGAlgHom_lof, GradedOpposite.unop_op]
    rw [← map_reverse, map_map, hφφ, NormalizedCubicalChain.map_id, LinearMap.id_apply,
      reverse_reverse]
  | add a b ha hb => rw [map_add, GradedOpposite.unop_add, map_add, GradedOpposite.unop_add, ha, hb]

/-- For an involutive anti-automorphism `φ`, the morphism out of the graded opposite is a left
inverse of the morphism into it. -/
@[simp]
theorem cubicalChainOpReverseDGAlgHom_cubicalChainReverseDGAlgHom (φ : G →ₜ* Gᵐᵒᵖ)
    (hφ : ∀ g, (φ (φ g).unop).unop = g) (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainOpReverseDGAlgHom R φ (cubicalChainReverseDGAlgHom R φ a) = a := by
  rw [← GradedOpposite.op_unop _ (cubicalChainReverseDGAlgHom R φ a),
    cubicalChainOpReverseDGAlgHom_op,
    unop_cubicalChainReverseDGAlgHom_unop_cubicalChainReverseDGAlgHom φ hφ]

/-- For an involutive anti-automorphism `φ`, the morphism out of the graded opposite is a right
inverse of the morphism into it. -/
@[simp]
theorem cubicalChainReverseDGAlgHom_cubicalChainOpReverseDGAlgHom (φ : G →ₜ* Gᵐᵒᵖ)
    (hφ : ∀ g, (φ (φ g).unop).unop = g) (x : GradedOpposite (cubicalChainInternalGrading G R)) :
    cubicalChainReverseDGAlgHom R φ (cubicalChainOpReverseDGAlgHom R φ x) = x := by
  rw [← GradedOpposite.op_unop _ x, cubicalChainOpReverseDGAlgHom_op,
    ← GradedOpposite.op_unop _ (cubicalChainReverseDGAlgHom R φ _),
    unop_cubicalChainReverseDGAlgHom_unop_cubicalChainReverseDGAlgHom φ hφ]

/-- The morphism `C^□_*(G; R) → C^□_*(G'; R)ᵒᵖ` induced by a continuous anti-homomorphism `φ`,
read out of the graded opposite, is the push-forward along `φ` of the signed reversal. -/
theorem unop_cubicalChainReverseDGAlgHom (φ : G →ₜ* G'ᵐᵒᵖ)
    (a : normalizedCubicalChainAlgebra G R) :
    GradedOpposite.unop (cubicalChainInternalGrading G' R) (cubicalChainReverseDGAlgHom R φ a) =
      cubicalChainSumMap R φ.unopContinuousMap (cubicalChainSumReverse G R a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n c => rw [← DirectSum.lof_eq_of R, cubicalChainReverseDGAlgHom_lof, GradedOpposite.unop_op,
      cubicalChainSumReverse_lof, cubicalChainSumMap_lof]
  | add a b ha hb => rw [map_add, GradedOpposite.unop_add, ha, hb, map_add, map_add]

end AlgHom

end TauCeti

end
