/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Reverse
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Hom
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Opposite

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
`C^□_*(G; R)ᵒᵖ → C^□_*(G'; R)` (`TauCeti.cubicalChainOpReverseDGAlgHom`): the Koszul signs of the
two graded opposite products cancel. It carries twisting cocycles with values in `C^□_*(G; R)ᵒᵖ`
to twisting cocycles with values in `C^□_*(G'; R)`. The graded opposite is taken for the
cohomological grading of the cubical chains, read as an internal grading
(`TauCeti.cubicalChainInternalGrading`).

For a monoid with an involutive anti-automorphism `φ`, such as the Moore loops with their
reversal, the two morphisms are mutually inverse
(`TauCeti.cubicalChainOpReverseDGAlgHom_cubicalChainReverseDGAlgHom`,
`TauCeti.cubicalChainReverseDGAlgHom_cubicalChainOpReverseDGAlgHom`): `φ` identifies `C^□_*(G; R)`
with its graded opposite.

## Main definitions

* `TauCeti.cubicalChainInternalGrading G R`: the cohomological grading of `C^□_*(G; R)` as an
  internal grading.
* `TauCeti.cubicalChainReverseDGAlgHom R φ`: the morphism of DG algebras
  `C^□_*(G; R) → C^□_*(G'; R)ᵒᵖ` induced by a continuous anti-homomorphism `φ`.
* `TauCeti.cubicalChainOpReverseDGAlgHom R φ`: the morphism of DG algebras
  `C^□_*(G; R)ᵒᵖ → C^□_*(G'; R)` induced by `φ`.
* `ContinuousMonoidHom.unopContinuousMap φ`: the continuous map underlying an anti-homomorphism.

## Main results

* `TauCeti.NormalizedCubicalChain.map_reverse_mul`: the pushed-forward signed reversal reverses
  the Pontryagin product with the Koszul sign.
* `TauCeti.cubicalChainReverseDGAlgHom_lof`: the morphism on a chain of dimension `n`.
* `TauCeti.cubicalChainReverseDGAlgHom_cubicalChainPoint`: it sends `[g]` to `op [φ g]`.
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

section Grading

variable (G : Type*) [Monoid G] [TopologicalSpace G] [ContinuousMul G] (R : Type*) [CommRing R]

-- The module structure is the one of the algebra, as the graded opposite asks.
/-- The cohomological grading of the cubical chains `C^□_*(G; R)`, with `C^□_n` in degree `-n`, as
an internal grading: the grading of which `C^□_*(G; R)ᵒᵖ` is the Koszul-signed opposite. -/
abbrev cubicalChainInternalGrading :
    @InternalGrading R (normalizedCubicalChainAlgebra G R) _
      NonUnitalNonAssocSemiring.toAddCommMonoid Algebra.toModule ℤ _ :=
  InternalGrading.ofDecomposition (cubicalChainGrading G R)

/-- The internal grading of the cubical chains of a topological monoid is a graded algebra. -/
noncomputable instance : GradedAlgebra (cubicalChainInternalGrading G R).piece :=
  { }

/-- `C^□_*(G; R)` is a differential graded algebra for its internal grading. -/
theorem cubicalChainInternalGrading_isDGAlgebra :
    IsDGAlgebra (cubicalChainInternalGrading G R).piece (cubicalChainDifferential G R) where
  map_mem ha := by
    rw [InternalGrading.ofDecomposition_piece] at ha ⊢
    exact (cubicalChain_isDGAlgebra G R).map_mem ha
  sq_zero := (cubicalChain_isDGAlgebra G R).sq_zero
  leibniz ha := (cubicalChain_isDGAlgebra G R).leibniz <| by
    rwa [InternalGrading.ofDecomposition_piece] at ha

/-- A chain of dimension `n` lies in degree `-n` of the internal grading. -/
theorem cubicalChainLof_mem_cubicalChainInternalGrading {n : ℕ}
    (y : NormalizedCubicalChain G R n) :
    cubicalChainLof G R n y ∈ (cubicalChainInternalGrading G R).piece (-n) := by
  rw [InternalGrading.ofDecomposition_piece]
  exact cubicalChainLof_mem G R y

end Grading

variable {G G' : Type*} [Monoid G] [TopologicalSpace G] [Monoid G'] [TopologicalSpace G']
  {R : Type*} [CommRing R]

/-- The continuous map `G → G'` underlying a continuous anti-homomorphism `G →ₜ* G'ᵐᵒᵖ`. -/
def _root_.ContinuousMonoidHom.unopContinuousMap (φ : G →ₜ* G'ᵐᵒᵖ) : C(G, G') :=
  MulOpposite.opHomeomorph.symm.toContinuousMap.comp φ.toContinuousMap

@[simp]
theorem _root_.ContinuousMonoidHom.unopContinuousMap_apply (φ : G →ₜ* G'ᵐᵒᵖ) (g : G) :
    φ.unopContinuousMap g = (φ g).unop :=
  (rfl)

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
  -- `φ (g * h) = φ h * φ g`: the multiplication followed by `φ` is the exchange of the factors,
  -- followed by `φ × φ` and the multiplication.
  have key : (φ.unopContinuousMap.comp (mulMap G)).comp
      (Homeomorph.prodComm G G).toContinuousMap =
        (mulMap G').comp (φ.unopContinuousMap.prodMap φ.unopContinuousMap) := by
    ext x
    simp [MulOpposite.unop_mul]
  rw [mul_def, ← map_reverse, map_map, reverse_crossProduct, map_smul, map_map, key, map_comp,
    LinearMap.comp_apply, map_cast, map_crossProduct, mul_def, map_cast]

end NormalizedCubicalChain

open NormalizedCubicalChain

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
      rw [GradedOpposite.op_mul _ (cubicalChainLof_mem_cubicalChainInternalGrading G' R _)
          (cubicalChainLof_mem_cubicalChainInternalGrading G' R _),
        map_reverse_mul, map_smul, cubicalChainLof_cast, ← cubicalChainLof_mul,
        GradedOpposite.op_smul, neg_mul_neg, ← Nat.cast_mul, Units.smul_def,
        Int.coe_negOnePow_natCast, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg,
        Int.cast_one])

/-- The induced algebra homomorphism on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainReverseAlgHom_lof (φ : G →ₜ* G'ᵐᵒᵖ) (n : ℕ)
    (y : NormalizedCubicalChain G R n) :
    cubicalChainReverseAlgHom R φ (cubicalChainLof G R n y) =
      GradedOpposite.op (cubicalChainInternalGrading G' R)
        (cubicalChainLof G' R n (map R φ.unopContinuousMap n (reverse G R n y))) := by
  simp only [cubicalChainReverseAlgHom, lof_eq_of, toAlgebra_apply, toSemiring, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, toAddMonoid_of, LinearMap.toAddMonoidHom_coe,
    LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    GradedOpposite.opLinearEquiv_apply]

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
    exact cubicalChainLof_mem_cubicalChainInternalGrading G' R _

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
    map_ofCube, SingularCube.comp_point, cubicalChainPoint_def]
  rfl

/-- `unop` of an integer multiple in a graded opposite is the integer multiple of `unop`. -/
private theorem unop_intSMul {A : Type*} [Ring A] [Algebra R A] (H : InternalGrading R A ℤ)
    (n : ℤ) (x : GradedOpposite H) :
    GradedOpposite.unop H (n • x) = n • GradedOpposite.unop H x := by
  rw [← GradedOpposite.opLinearEquiv_symm_apply, ← GradedOpposite.opLinearEquiv_symm_apply,
    map_zsmul]

/-- The reversal of a product taken in the graded opposite, read back through `unop`, is the
product of the reversals: `unop (Φ (unop (op a * op b))) = unop (Φ a) * unop (Φ b)` for
`Φ = cubicalChainReverseAlgHom R φ`. -/
private theorem unop_cubicalChainReverseAlgHom_unop_op_mul_op (φ : G →ₜ* G'ᵐᵒᵖ)
    (a b : normalizedCubicalChainAlgebra G R) :
    GradedOpposite.unop (cubicalChainInternalGrading G' R) (cubicalChainReverseAlgHom R φ
      (GradedOpposite.unop (cubicalChainInternalGrading G R)
        (GradedOpposite.op (cubicalChainInternalGrading G R) a *
          GradedOpposite.op (cubicalChainInternalGrading G R) b))) =
      GradedOpposite.unop (cubicalChainInternalGrading G' R) (cubicalChainReverseAlgHom R φ a) *
        GradedOpposite.unop (cubicalChainInternalGrading G' R)
          (cubicalChainReverseAlgHom R φ b) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' =>
    rw [GradedOpposite.op_add, add_mul, GradedOpposite.unop_add, map_add, GradedOpposite.unop_add,
      ha, ha', map_add, GradedOpposite.unop_add, add_mul]
  | of p u =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' =>
      rw [GradedOpposite.op_add, mul_add, GradedOpposite.unop_add, map_add,
        GradedOpposite.unop_add, hb, hb', map_add, GradedOpposite.unop_add, mul_add]
    | of q v =>
      -- Both sides are the product of the two reversed chains: the Koszul signs of the two graded
      -- opposite products cancel.
      rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R,
        GradedOpposite.op_mul _ (cubicalChainLof_mem_cubicalChainInternalGrading G R u)
          (cubicalChainLof_mem_cubicalChainInternalGrading G R v)]
      simp only [Units.smul_def, unop_intSMul, GradedOpposite.unop_op, map_zsmul,
        _root_.map_mul, cubicalChainReverseAlgHom_lof]
      rw [GradedOpposite.op_mul _ (cubicalChainLof_mem_cubicalChainInternalGrading G' R _)
        (cubicalChainLof_mem_cubicalChainInternalGrading G' R _), Units.smul_def, unop_intSMul,
        GradedOpposite.unop_op, smul_smul, ← Units.val_mul, mul_comm (-(q : ℤ)),
        Int.units_mul_self, Units.val_one, one_smul]

variable (R) in
/-- The algebra homomorphism `C^□_*(G; R)ᵒᵖ → C^□_*(G'; R)` induced by a continuous
anti-homomorphism `φ`: `op a` goes to `φ_* (reverse a)`. -/
def cubicalChainOpReverseAlgHom (φ : G →ₜ* G'ᵐᵒᵖ) :
    GradedOpposite (cubicalChainInternalGrading G R) →ₐ[R] normalizedCubicalChainAlgebra G' R :=
  AlgHom.ofLinearMap
    ((GradedOpposite.opLinearEquiv (cubicalChainInternalGrading G' R)).symm.toLinearMap ∘ₗ
      (cubicalChainReverseAlgHom R φ).toLinearMap ∘ₗ
        (GradedOpposite.opLinearEquiv (cubicalChainInternalGrading G R)).symm.toLinearMap)
    (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        GradedOpposite.opLinearEquiv_symm_apply, AlgHom.toLinearMap_apply,
        GradedOpposite.unop_one, _root_.map_one])
    (fun x y ↦ by
      obtain ⟨a, rfl⟩ : ∃ a, GradedOpposite.op (cubicalChainInternalGrading G R) a = x :=
        ⟨_, GradedOpposite.op_unop _ x⟩
      obtain ⟨b, rfl⟩ : ∃ b, GradedOpposite.op (cubicalChainInternalGrading G R) b = y :=
        ⟨_, GradedOpposite.op_unop _ y⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        GradedOpposite.opLinearEquiv_symm_apply, AlgHom.toLinearMap_apply,
        unop_cubicalChainReverseAlgHom_unop_op_mul_op, GradedOpposite.unop_op])

/-- The induced algebra homomorphism out of the graded opposite on `op a`. -/
@[simp]
theorem cubicalChainOpReverseAlgHom_op (φ : G →ₜ* G'ᵐᵒᵖ) (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainOpReverseAlgHom R φ (GradedOpposite.op (cubicalChainInternalGrading G R) a) =
      GradedOpposite.unop (cubicalChainInternalGrading G' R) (cubicalChainReverseAlgHom R φ a) := by
  simp [cubicalChainOpReverseAlgHom]

/-- The induced algebra homomorphism out of the graded opposite preserves the cohomological
degree. -/
theorem cubicalChainOpReverseAlgHom_mem (φ : G →ₜ* G'ᵐᵒᵖ) {i : ℤ}
    {x : GradedOpposite (cubicalChainInternalGrading G R)}
    (hx : x ∈ (GradedOpposite.grading (cubicalChainInternalGrading G R)).piece i) :
    cubicalChainOpReverseAlgHom R φ x ∈ cubicalChainGrading G' R i := by
  obtain ⟨a, rfl⟩ : ∃ a, GradedOpposite.op (cubicalChainInternalGrading G R) a = x :=
    ⟨_, GradedOpposite.op_unop _ x⟩
  rw [GradedOpposite.op_mem_piece_iff, InternalGrading.ofDecomposition_piece] at hx
  have h := cubicalChainReverseAlgHom_mem φ hx
  rwa [GradedOpposite.mem_piece_iff, InternalGrading.ofDecomposition_piece, ←
    cubicalChainOpReverseAlgHom_op] at h

/-- The induced algebra homomorphism out of the graded opposite commutes with the differentials. -/
theorem cubicalChainDifferential_cubicalChainOpReverseAlgHom (φ : G →ₜ* G'ᵐᵒᵖ)
    (x : GradedOpposite (cubicalChainInternalGrading G R)) :
    cubicalChainDifferential G' R (cubicalChainOpReverseAlgHom R φ x) =
      cubicalChainOpReverseAlgHom R φ
        (GradedOpposite.differential (cubicalChainInternalGrading G R)
          (cubicalChainDifferential G R) x) := by
  obtain ⟨a, rfl⟩ : ∃ a, GradedOpposite.op (cubicalChainInternalGrading G R) a = x :=
    ⟨_, GradedOpposite.op_unop _ x⟩
  rw [GradedOpposite.differential_op, cubicalChainOpReverseAlgHom_op,
    cubicalChainOpReverseAlgHom_op, ← GradedOpposite.differential_unop,
    differential_cubicalChainReverseAlgHom]

variable (R) in
/-- **The morphism of DG algebras** `C^□_*(G; R)ᵒᵖ → C^□_*(G'; R)` induced by a continuous
anti-homomorphism `φ : G → G'`: `op a` goes to `φ_* (reverse a)`. It carries twisting cocycles with
values in `C^□_*(G; R)ᵒᵖ` to twisting cocycles with values in `C^□_*(G'; R)`. -/
def cubicalChainOpReverseDGAlgHom (φ : G →ₜ* G'ᵐᵒᵖ) :
    DGAlgHom (cubicalChainInternalGrading_isDGAlgebra G R).gradedOpposite
      (cubicalChain_isDGAlgebra G' R) where
  toAlgHom := cubicalChainOpReverseAlgHom R φ
  map_mem := cubicalChainOpReverseAlgHom_mem φ
  map_d' := cubicalChainDifferential_cubicalChainOpReverseAlgHom φ

/-- The induced DG algebra morphism out of the graded opposite on `op a`. -/
@[simp]
theorem cubicalChainOpReverseDGAlgHom_op (φ : G →ₜ* G'ᵐᵒᵖ)
    (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainOpReverseDGAlgHom R φ (GradedOpposite.op (cubicalChainInternalGrading G R) a) =
      GradedOpposite.unop (cubicalChainInternalGrading G' R) (cubicalChainReverseDGAlgHom R φ a) :=
  cubicalChainOpReverseAlgHom_op φ a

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
    exact hφ g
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

end AlgHom

end TauCeti

end
