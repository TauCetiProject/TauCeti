/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Bimodule
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Hom
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Prism
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Module
public import TauCeti.Algebra.Homology.DG.Module.Right.Derived.Restriction
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso
public import TauCeti.Algebra.Homology.DG.Module.TensorProduct.Differential

/-!
# Homotopic monoid homomorphisms induce isomorphic derived restrictions

Let `f₀, f₁ : G →ₜ* G'` be continuous homomorphisms of topological monoids, joined by a homotopy
`H` through monoid homomorphisms (`TauCeti.MonoidHomotopy`). They induce morphisms of DG algebras
of cubical chains `C^□_*(G; R) → C^□_*(G'; R)`, and so two restrictions of scalars from right DG
modules over `C^□_*(G'; R)` to right DG modules over `C^□_*(G; R)`. These restrictions are
different functors, but they become isomorphic on derived categories
(`TauCeti.MonoidHomotopy.derivedRestrictScalarsIso`).

The comparison goes through the chains of the **cylinder** `G' × I` of `H`
(`TauCeti.MonoidHomotopy.Cylinder`), on which `G'` acts on the left on the first factor and `G`
acts on the right through the slice of `H` at the second coordinate,
`(x, s) · g = (x H(s, g), s)`. Its chains form a DG `(C^□_*(G'), C^□_*(G))`-bimodule `B`. For a
right DG module `M` over `C^□_*(G')` and an end `t ∈ {0, 1}` of the homotopy, tensoring with the
point chain `[(1, t)]` is a morphism of right DG modules over `C^□_*(G)`

`M|_{f_t} → M ⊗ B`,  `m ↦ m ⊗ [(1, t)]`

(`TauCeti.MonoidHomotopy.tensorCylinderPoint`), natural in `M`, from the restriction of `M` along
`f_t`. It is a quasi-isomorphism (`TauCeti.MonoidHomotopy.isQuasiIso_tensorCylinderPoint`): the
projection `G' × I → G'` commutes with the left actions, so `m ⊗ c ↦ m · pr_*(c)` is a map back,
over the ground ring, whose composite with `m ↦ m ⊗ [(1, t)]` is the identity of `M`; the other
composite is the push-forward along `(x, s) ↦ (x, t)`, which the equivariant homotopy
`(τ, (x, s)) ↦ (x, (1 - τ) s + τ t)` joins to the identity through a homotopy that is graded
linear for the left action. So the two restrictions are joined by the zigzag of quasi-isomorphisms
`M|_{f₀} → M ⊗ B ← M|_{f₁}`, naturally in `M`.

When `f₀` is trivial and `f₁` the identity, `H` is a contraction of `G` through monoid
endomorphisms, such as the scaling `(t, L) ↦ t L` of the half-line `[0, ∞)` under addition. The
restriction along the trivial homomorphism is the restriction along the augmentation
`ε : C^□_*(G; R) → R` followed by the unit `R → C^□_*(G; R)`
(`TauCeti.cubicalChainDGAlgHom_one`). So derived restriction along the augmentation is an
equivalence between the derived category of DG modules over `R`, the chain complexes, and that of
right DG modules over `C^□_*(G; R)`, with inverse the derived restriction along the unit
(`TauCeti.MonoidHomotopy.augmentationDerivedEquivalence`). For a contractible monoid the
augmentation is already a quasi-isomorphism of DG algebras, and restriction along any
quasi-isomorphism of DG algebras is an equivalence of derived categories, but the general proof
resolves modules by semi-free ones. The homotopy through monoid homomorphisms instead gives the
explicit natural zigzag above, with no resolution.

## Main definitions

* `TauCeti.MonoidHomotopy f₀ f₁`: a homotopy between continuous monoid homomorphisms through
  monoid homomorphisms.
* `TauCeti.MonoidHomotopy.Cylinder H`: the cylinder `G' × I` with its two actions.
* `TauCeti.MonoidHomotopy.cylinderBimodule H R`: its chains, a DG bimodule.
* `TauCeti.MonoidHomotopy.tensorCylinderPoint H M hf`: the morphism `M|_{f_t} → M ⊗ B`,
  `m ↦ m ⊗ [(1, t)]`, at an end `t` where `H` is `f`, and
  `TauCeti.MonoidHomotopy.tensorCylinderPointNatTrans H R hf` the same as a natural
  transformation.
* `TauCeti.MonoidHomotopy.derivedRestrictScalarsIso H R`: the isomorphism of derived restrictions.
* `TauCeti.MonoidHomotopy.augmentationDerivedEquivalence R H`: for a contraction, derived
  restriction along the augmentation is an equivalence.

## Main results

* `TauCeti.MonoidHomotopy.isQuasiIso_tensorCylinderPoint`: tensoring with `[(1, t)]` is a
  quasi-isomorphism.
* `TauCeti.MonoidHomotopy.tensorCylinderPoint_naturality`: it is natural in the module.

## References

* B. Keller, *Deriving DG categories*, Ann. Sci. École Norm. Sup. (4) 27 (1994), Section 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2.
-/

public noncomputable section

open CategoryTheory MulOpposite unitInterval

namespace TauCeti

universe u v w uM

variable {G : Type u} {G' : Type v} [Monoid G] [TopologicalSpace G] [Monoid G']
  [TopologicalSpace G']

/-- A **homotopy of continuous monoid homomorphisms** from `f₀` to `f₁ : G →ₜ* G'` through monoid
homomorphisms: a homotopy each of whose time slices `H(t, ·)` is a monoid homomorphism. -/
abbrev MonoidHomotopy (f₀ f₁ : G →ₜ* G') :=
  ContinuousMap.HomotopyWith (f₀ : C(G, G')) f₁ fun f ↦ f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y

namespace MonoidHomotopy

variable {f₀ f₁ : G →ₜ* G'} (H : MonoidHomotopy f₀ f₁)

/-- Each time slice of a monoid homotopy sends the unit to the unit. -/
@[simp]
theorem apply_mk_one (t : I) : H (t, 1) = 1 := by
  simpa only [ContinuousMap.Homotopy.curry_apply, ContinuousMap.HomotopyWith.coe_toHomotopy]
    using (H.prop t).1

/-- Each time slice of a monoid homotopy is multiplicative. -/
theorem apply_mk_mul (t : I) (x y : G) : H (t, x * y) = H (t, x) * H (t, y) := by
  simpa only [ContinuousMap.Homotopy.curry_apply, ContinuousMap.HomotopyWith.coe_toHomotopy]
    using (H.prop t).2 x y

/-- The **cylinder** of a monoid homotopy `H` from `f₀` to `f₁ : G →ₜ* G'`: the space `G' × I`,
with `G'` acting on the left on the first factor, `g' · (x, s) = (g' x, s)`, and `G` acting on the
right through the slice of `H` at the second coordinate, `(x, s) · g = (x H(s, g), s)`. -/
@[ext]
structure Cylinder (H : MonoidHomotopy f₀ f₁) where
  /-- The point `(x, s)` of the cylinder. -/
  mk ::
  /-- The coordinate in `G'`. -/
  fst : G'
  /-- The time coordinate. -/
  snd : I

namespace Cylinder

variable {H}

/-- The cylinder is the product `G' × I` as a set. -/
def equivProd : H.Cylinder ≃ G' × I where
  toFun p := (p.fst, p.snd)
  invFun q := ⟨q.1, q.2⟩

instance : TopologicalSpace H.Cylinder := TopologicalSpace.induced equivProd inferInstance

/-- The cylinder is homeomorphic to the product `G' × I`. -/
def homeomorphProd : H.Cylinder ≃ₜ G' × I where
  toEquiv := equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

theorem continuous_fst : Continuous (fst (H := H)) :=
  _root_.continuous_fst.comp homeomorphProd.continuous

theorem continuous_snd : Continuous (snd (H := H)) :=
  _root_.continuous_snd.comp homeomorphProd.continuous

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → G'} {g : X → I}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ (⟨f x, g x⟩ : H.Cylinder) :=
  homeomorphProd.symm.continuous.comp (hf.prodMk hg)

variable (H)

/-- `G'` acts on the left on the first factor. -/
instance : MulAction G' H.Cylinder where
  smul g p := ⟨g * p.fst, p.snd⟩
  one_smul _ := Cylinder.ext (one_mul _) rfl
  mul_smul _ _ _ := Cylinder.ext (mul_assoc _ _ _) rfl

@[simp]
theorem smul_mk (g x : G') (s : I) : g • (⟨x, s⟩ : H.Cylinder) = ⟨g * x, s⟩ := (rfl)

/-- `G` acts on the right through the slice of `H` at the second coordinate. -/
instance : MulAction Gᵐᵒᵖ H.Cylinder where
  smul g p := ⟨p.fst * H (p.snd, g.unop), p.snd⟩
  one_smul p := Cylinder.ext ((congrArg (p.fst * ·) (H.apply_mk_one p.snd)).trans (mul_one _)) rfl
  mul_smul g g' p := Cylinder.ext
    ((congrArg (p.fst * ·) (H.apply_mk_mul p.snd g'.unop g.unop)).trans (mul_assoc _ _ _).symm) rfl

@[simp]
theorem op_smul_mk (g : G) (x : G') (s : I) :
    op g • (⟨x, s⟩ : H.Cylinder) = ⟨x * H (s, g), s⟩ := (rfl)

instance : SMulCommClass G' Gᵐᵒᵖ H.Cylinder where
  smul_comm _ _ _ := Cylinder.ext (mul_assoc _ _ _).symm rfl

/-- The inclusion `x ↦ (x, t)` of the slice at time `t`, which commutes with the left actions. -/
private def inclusion (t : I) : C(G', H.Cylinder) :=
  ⟨fun x ↦ ⟨x, t⟩, continuous_mk continuous_id continuous_const⟩

@[simp]
private theorem inclusion_apply (t : I) (x : G') : inclusion H t x = ⟨x, t⟩ := (rfl)

/-- The projection `(x, s) ↦ x` onto `G'`, which commutes with the left actions. -/
private def projection : C(H.Cylinder, G') := ⟨fst, continuous_fst⟩

@[simp]
private theorem projection_apply (p : H.Cylinder) : projection H p = p.fst := (rfl)

/-- The homotopy `(τ, (x, s)) ↦ (x, (1 - τ) s + τ t)` from the identity of the cylinder to the
push-forward `(x, s) ↦ (x, t)` onto the slice at time `t`. Each of its time slices commutes with
the left action of `G'`. -/
private def sliceHomotopy (t : I) :
    (ContinuousMap.id H.Cylinder).Homotopy ((inclusion H t).comp (projection H)) where
  toFun q := ⟨q.2.fst, Set.projIcc 0 1 zero_le_one ((1 - (q.1 : ℝ)) * q.2.snd + q.1 * t)⟩
  continuous_toFun := continuous_mk (continuous_fst.comp _root_.continuous_snd)
    (continuous_projIcc.comp (((continuous_const.sub
      (continuous_subtypeVal.comp _root_.continuous_fst)).mul
        (continuous_subtypeVal.comp (continuous_snd.comp _root_.continuous_snd))).add
      ((continuous_subtypeVal.comp _root_.continuous_fst).mul continuous_const)))
  map_zero_left p := Cylinder.ext rfl (by simp)
  map_one_left p := Cylinder.ext rfl (by simp)

private theorem sliceHomotopy_smul (t τ : I) (g : G') (p : H.Cylinder) :
    sliceHomotopy H t (τ, g • p) = g • sliceHomotopy H t (τ, p) :=
  (rfl)

variable [ContinuousMul G']

instance : ContinuousSMul G' H.Cylinder where
  continuous_smul := continuous_mk
    (_root_.continuous_fst.mul (continuous_fst.comp _root_.continuous_snd))
    (continuous_snd.comp _root_.continuous_snd)

instance : ContinuousSMul Gᵐᵒᵖ H.Cylinder where
  continuous_smul := continuous_mk
    ((continuous_fst.comp _root_.continuous_snd).mul (H.continuous.comp
      ((continuous_snd.comp _root_.continuous_snd).prodMk
        (continuous_unop.comp _root_.continuous_fst))))
    (continuous_snd.comp _root_.continuous_snd)

end Cylinder

section Chains

variable {R : Type w} [CommRing R]

variable (R) in
/-- The point chain `[(1, t)]` of the cylinder. -/
def cylinderPoint (t : I) : cubicalChainModule H.Cylinder G R :=
  cubicalChainModuleLof _ _ R 0
    (NormalizedCubicalChain.ofCube _ R (SingularCube.point (⟨1, t⟩ : H.Cylinder)))

variable (R) in
theorem cylinderPoint_def (t : I) :
    cylinderPoint H R t = cubicalChainModuleLof _ _ R 0
      (NormalizedCubicalChain.ofCube _ R (SingularCube.point (⟨1, t⟩ : H.Cylinder))) :=
  (rfl)

/-- The point chain has degree `0`. -/
private theorem cylinderPoint_mem (t : I) :
    cylinderPoint H R t ∈ cubicalChainModuleGrading H.Cylinder G R 0 :=
  mem_cubicalChainModuleGrading_iff.2 (Or.inr ⟨0, _, by simp, rfl⟩)

/-- The point chain is a cycle. -/
@[simp]
private theorem cubicalChainModuleDifferential_cylinderPoint (t : I) :
    cubicalChainModuleDifferential _ _ R (cylinderPoint H R t) = 0 :=
  cubicalChainModuleDifferential_lof_zero _

variable (R) in
/-- The push-forward of chains along the projection of the cylinder onto `G'`, landing in the
chain algebra of `G'`. -/
private def projectionChain :
    cubicalChainModule H.Cylinder G R →ₗ[R] normalizedCubicalChainAlgebra G' R :=
  cubicalChainSumMap R (Cylinder.projection H) ∘ₗ (cubicalChainModuleEquiv _ _ R).toLinearMap

/-- On a homogeneous chain, `projectionChain` is the push-forward of the chain. -/
@[simp]
private theorem projectionChain_lof {n : ℕ} (c : NormalizedCubicalChain H.Cylinder R n) :
    projectionChain H R (cubicalChainModuleLof _ G R n c) =
      cubicalChainLof G' R n (NormalizedCubicalChain.map R (Cylinder.projection H) n c) := by
  simp [projectionChain, cubicalChainSumMap_lof]

/-- `projectionChain` commutes with the differentials. -/
private theorem projectionChain_differential (x : cubicalChainModule H.Cylinder G R) :
    projectionChain H R (cubicalChainModuleDifferential _ _ R x) =
      cubicalChainDifferential G' R (projectionChain H R x) := by
  simp only [projectionChain, LinearMap.comp_apply, LinearEquiv.coe_coe,
    cubicalChainModuleEquiv_differential, cubicalChainDifferential_cubicalChainSumMap]

variable (R) in
/-- The chain homotopy on the chains of the cylinder from the identity to the push-forward onto the
slice at time `t`: the prism with time last of `TauCeti.MonoidHomotopy.Cylinder.sliceHomotopy`. -/
private def sliceChainHomotopy (t : I) :
    cubicalChainModule H.Cylinder G R →ₗ[R] cubicalChainModule H.Cylinder G R :=
  cubicalChainModulePrismLast R (Cylinder.sliceHomotopy H t)

/-- **The push-forward onto a slice is homotopic to the identity.** -/
private theorem sliceChainHomotopy_spec (t : I) (x : cubicalChainModule H.Cylinder G R) :
    cubicalChainModuleLinearMap R ((Cylinder.inclusion H t).comp (Cylinder.projection H)) x - x =
      cubicalChainModuleDifferential _ _ R (sliceChainHomotopy H R t x) +
        sliceChainHomotopy H R t (cubicalChainModuleDifferential _ _ R x) := by
  rw [sliceChainHomotopy, cubicalChainModuleDifferential_prismLast_add_prismLast_differential,
    cubicalChainModuleLinearMap_id, LinearMap.id_apply]

/-- The projection sends the point chain `[(1, t)]` to the unit. -/
@[simp]
private theorem projectionChain_cylinderPoint (t : I) :
    projectionChain H R (cylinderPoint H R t) = 1 := by
  rw [cylinderPoint, projectionChain_lof, NormalizedCubicalChain.map_ofCube, ← cubicalChainLof_one,
    NormalizedCubicalChain.one_def]
  exact congrArg _ (congrArg _ (ContinuousMap.ext fun _ ↦ by simp [SingularCube.point_apply]))

variable [ContinuousMul G']

/-- `projectionChain` is linear for the chains of `G'` acting in front. -/
private theorem projectionChain_smul (α : normalizedCubicalChainAlgebra G' R)
    (x : cubicalChainModule H.Cylinder G R) :
    projectionChain H R (α • x) = α * projectionChain H R x := by
  induction x using cubicalChainModule.induction_on with
  | add x x' hx hx' => rw [smul_add, map_add, hx, hx', map_add, mul_add]
  | lof q c =>
    induction α using DirectSum.induction_on with
    | zero => simp
    | add α α' hα hα' => rw [add_smul, map_add, hα, hα', add_mul]
    | of p y =>
      rw [← DirectSum.lof_eq_of R, lof_smul_cubicalChainModuleLof, projectionChain_lof,
        projectionChain_lof, cubicalChainLof_mul, NormalizedCubicalChain.map_leftAct _
          (fun g p ↦ rfl), NormalizedCubicalChain.leftAct_eq_mul]

/-- Acting on `[(1, t)]` after `projectionChain` is the push-forward onto the slice at time `t`. -/
private theorem projectionChain_smul_cylinderPoint (t : I) (x : cubicalChainModule H.Cylinder G R) :
    projectionChain H R x • cylinderPoint H R t =
      cubicalChainModuleLinearMap R ((Cylinder.inclusion H t).comp (Cylinder.projection H)) x := by
  induction x using cubicalChainModule.induction_on with
  | add x x' hx hx' => rw [map_add, add_smul, hx, hx', map_add]
  | lof q c =>
    rw [projectionChain_lof, cylinderPoint, lof_smul_cubicalChainModuleLof,
      cubicalChainModuleLinearMap_lof, NormalizedCubicalChain.leftAct_ofCube_point_right _ _
        (Cylinder.inclusion H t) (fun g ↦ by simp), NormalizedCubicalChain.map_comp,
      LinearMap.comp_apply]
    rfl

/-- The slice homotopy is graded linear for the chains of `G'` acting in front. -/
private theorem sliceChainHomotopy_smul (t : I) {i : ℤ} {α : normalizedCubicalChainAlgebra G' R}
    (hα : α ∈ cubicalChainGrading G' R i) (x : cubicalChainModule H.Cylinder G R) :
    sliceChainHomotopy H R t (α • x) = i.negOnePow • (α • sliceChainHomotopy H R t x) :=
  cubicalChainModulePrismLast_smul _ (fun τ g p ↦ Cylinder.sliceHomotopy_smul H t τ g p) hα x

variable [ContinuousMul G]

variable (R) in
/-- The **chains of the cylinder**, a DG `(C^□_*(G'; R), C^□_*(G; R))`-bimodule. -/
abbrev cylinderBimodule :=
  cubicalChainBimoduleDG G' H.Cylinder G R

/-- **At an end `t` where `H` is the homomorphism `f`, the two actions agree on `[(1, t)]`**:
a chain `a` of `G` acting on the right is the image of `a` under `f` acting on the left. -/
private theorem cubicalChainDGAlgHom_smul_cylinderPoint {t : I} {f : G →ₜ* G'}
    (hf : ∀ g, H (t, g) = f g) (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainDGAlgHom R f a • cylinderPoint H R t = op a • cylinderPoint H R t := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => rw [map_add, add_smul, ha, ha', MulOpposite.op_add, add_smul]
  | of p y =>
    rw [← DirectSum.lof_eq_of R, cubicalChainDGAlgHom_lof, cylinderPoint,
      lof_smul_cubicalChainModuleLof, op_lof_smul_cubicalChainModuleLof,
      ← cubicalChainModuleLof_cast (Nat.zero_add p),
      NormalizedCubicalChain.cast_act_ofCube_point_left _ _ ((Cylinder.inclusion H t).comp
        f.toContinuousMap) (fun g ↦ by simp [hf]),
      NormalizedCubicalChain.leftAct_ofCube_point_right _ _ (Cylinder.inclusion H t)
        (fun g ↦ by simp), NormalizedCubicalChain.map_comp, LinearMap.comp_apply]
    rfl

end Chains

section Tensor

open BalancedTensorProduct DGRightModuleCat

attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

variable [ContinuousMul G] [ContinuousMul G'] {R : Type w} [CommRing R]
  (M : DGRightModuleCat.{w, max v w, uM} (cubicalChain_isDGAlgebra G' R))

-- Instance search does not identify the decomposition of a chain algebra used by a bundled module
-- with the one it finds for the grading itself, so the graded actions are supplied by hand.
local instance (N : DGRightModuleCat.{w, max v w, uM} (cubicalChain_isDGAlgebra G' R)) :
    SetLike.GradedSMul
      (InternalGrading.ofDecomposition (cubicalChainGrading G' R)).opposite.piece N.grading :=
  N.gradedSMul

local instance (N : DGRightModuleCat.{w, max v w, uM} (cubicalChain_isDGAlgebra G' R))
    (f : G →ₜ* G') : SetLike.GradedSMul
      (InternalGrading.ofDecomposition (cubicalChainGrading G R)).opposite.piece
      ((DGRightModuleCat.restrictScalars (cubicalChainDGAlgHom R f)).obj N).grading :=
  ((DGRightModuleCat.restrictScalars (cubicalChainDGAlgHom R f)).obj N).gradedSMul

local instance (N : DGRightModuleCat.{w, max v w, uM} (cubicalChain_isDGAlgebra G' R)) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition (cubicalChainGrading G R)).opposite.piece
      (tensorBimoduleObj N (cylinderBimodule H R)).grading :=
  (tensorBimoduleObj N (cylinderBimodule H R)).gradedSMul

/-- The map `M ⊗ C_*(G' × I) → M`, `m ⊗ c ↦ m · pr_*(c)`, for the projection `pr` of the cylinder
onto `G'`. It is linear over the ground ring only. -/
private def tensorCylinderAct : tensorBimoduleObj M (cylinderBimodule H R) →ₗ[R] M :=
  (rid R (normalizedCubicalChainAlgebra G' R) M).toLinearMap ∘ₗ
    map LinearMap.id (projectionChain H R) (fun _ _ ↦ rfl) (projectionChain_smul H)

/-- On pure tensors the map is `m ⊗ c ↦ m · pr_*(c)`. -/
@[simp]
private theorem tensorCylinderAct_tmul (m : M) (c : cubicalChainModule H.Cylinder G R) :
    tensorCylinderAct H M (tmul R (normalizedCubicalChainAlgebra G' R) m c) =
      op (projectionChain H R c) • m := by
  rw [tensorCylinderAct, LinearMap.comp_apply, map_tmul, LinearEquiv.coe_coe, rid_tmul,
    LinearMap.id_apply]

variable {M}

/-- The map `m ⊗ c ↦ m · pr_*(c)` commutes with the differentials. -/
private theorem differential_tensorCylinderAct (z : tensorBimoduleObj M (cylinderBimodule H R)) :
    M.differential (tensorCylinderAct H M z) =
      tensorCylinderAct H M ((tensorBimoduleObj M (cylinderBimodule H R)).differential z) := by
  have h := LinearMap.congr_fun
    (rid_comp_differential (cubicalChain_isDGAlgebra G' R) M.isDGRightModule)
    (map LinearMap.id (projectionChain H R) (fun _ _ ↦ rfl) (projectionChain_smul H) z)
  have h' := LinearMap.congr_fun (differential_naturality M.isDGRightModule
    (cylinderBimodule H R).isDGLeftModule M.isDGRightModule
    (cubicalChain_isDGAlgebra G' R).isDGLeftModule LinearMap.id (projectionChain H R)
    (fun _ _ ↦ rfl) (projectionChain_smul H) (LinearMap.isHomogeneous_id _) rfl
    (LinearMap.ext fun x ↦ (projectionChain_differential H x).symm)) z
  simp only [LinearMap.comp_apply] at h h'
  rw [tensorCylinderAct, LinearMap.comp_apply, LinearMap.comp_apply, ← h, h']

variable (M) in
/-- The chain homotopy `m ⊗ c ↦ (-1) ^ |m| m ⊗ K c` on `M ⊗ C_*(G' × I)`, for the homotopy `K`
from the identity of the chains of the cylinder to the push-forward onto the slice at time `t`. -/
private def tensorCylinderHomotopy (t : I) :
    tensorBimoduleObj M (cylinderBimodule H R) →ₗ[R] tensorBimoduleObj M (cylinderBimodule H R) :=
  koszulMapRight M.grading (fun hα x ↦ sliceChainHomotopy_smul H t hα x)

/-- **Tensoring with `[(1, t)]` after `m ⊗ c ↦ m · pr_*(c)` is homotopic to the identity.** -/
private theorem tmul_tensorCylinderAct (t : I) (z : tensorBimoduleObj M (cylinderBimodule H R)) :
    tmul R (normalizedCubicalChainAlgebra G' R) (tensorCylinderAct H M z)
        (cylinderPoint H R t) =
      z + (tensorBimoduleObj M (cylinderBimodule H R)).differential
          (tensorCylinderHomotopy H M t z) +
        tensorCylinderHomotopy H M t
          ((tensorBimoduleObj M (cylinderBimodule H R)).differential z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ha z z' hz hz' =>
    simp only [map_add, add_tmul, hz, hz']
    abel
  | ht m c =>
    have h := tmul_sub_tmul_eq_add_koszulMapRight (ℳ := M.grading)
      (N := (cylinderBimodule H R).carrier) (N' := (cylinderBimodule H R).carrier)
      (dN := (cylinderBimodule H R).differential) (dN' := (cylinderBimodule H R).differential)
      (D := (tensorBimoduleObj M (cylinderBimodule H R)).differential)
      (D' := (tensorBimoduleObj M (cylinderBimodule H R)).differential)
      M.isDGRightModule.isHomogeneous (fun hα x ↦ sliceChainHomotopy_smul H t hα x)
      (g₁ := cubicalChainModuleLinearMap R
        ((Cylinder.inclusion H t).comp (Cylinder.projection H)))
      (g₂ := LinearMap.id) (fun x ↦ sliceChainHomotopy_spec H t x)
      (fun hm x ↦ tensorBimoduleObj_differential_tmul hm x)
      (fun hm x ↦ tensorBimoduleObj_differential_tmul hm x) m c
    rw [LinearMap.id_apply, sub_eq_iff_eq_add'] at h
    rw [tensorCylinderAct_tmul, balance, projectionChain_smul_cylinderPoint, h, add_assoc,
      tensorCylinderHomotopy]

/-- **Tensoring with the point chain `[(1, t)]`** at an end `t` where `H` is the homomorphism `f`:
the morphism of right DG modules over `C^□_*(G; R)` from the restriction of `M` along `f` to
`M ⊗ C_*(G' × I)`, `m ↦ m ⊗ [(1, t)]`. It is a quasi-isomorphism
(`TauCeti.MonoidHomotopy.isQuasiIso_tensorCylinderPoint`). -/
def tensorCylinderPoint
    (M : DGRightModuleCat.{w, max v w, max v w uM} (cubicalChain_isDGAlgebra G' R)) {t : I}
    {f : G →ₜ* G'} (hf : ∀ g, H (t, g) = f g) :
    DGRightModuleHom
      ((DGRightModuleCat.restrictScalars (cubicalChainDGAlgHom R f)).obj M).isDGRightModule
      (tensorBimoduleObj M (cylinderBimodule H R)).isDGRightModule where
  toFun x := tmul R (normalizedCubicalChainAlgebra G' R)
    (restrictScalarsEquiv (cubicalChainDGAlgHom R f) M x) (cylinderPoint H R t)
  map_add' x y := by rw [map_add, add_tmul]
  map_smul' a x := by
    rw [RingHom.id_apply, restrictScalarsEquiv_smul, balance,
      cubicalChainDGAlgHom_smul_cylinderPoint H hf, op_unop, ← smul_tmul_right]
  map_mem' {q x} hx := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    simpa only [add_zero] using tmul_mem_tensorBimoduleObj_grading
      (N := cylinderBimodule H R) ((mem_restrictScalars_obj_grading _ M q x).1 hx)
      (cylinderPoint_mem H t)
  map_d' x := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [restrictScalarsEquiv_differential, BalancedTensorProduct.differential_tmul,
      cubicalChainModuleDifferential_cylinderPoint, tmul_zero, add_zero]

/-- The morphism `m ↦ m ⊗ [(1, t)]` on underlying elements. -/
@[simp]
theorem tensorCylinderPoint_apply
    {M : DGRightModuleCat.{w, max v w, max v w uM} (cubicalChain_isDGAlgebra G' R)} {t : I}
    {f : G →ₜ* G'} (hf : ∀ g, H (t, g) = f g)
    (x : (DGRightModuleCat.restrictScalars (cubicalChainDGAlgHom R f)).obj M) :
    tensorCylinderPoint.{u, v, w, uM} H M hf x =
      tmul R (normalizedCubicalChainAlgebra G' R)
        (restrictScalarsEquiv (cubicalChainDGAlgHom R f) M x) (cylinderPoint H R t) :=
  (rfl)

/-- **Tensoring with `[(1, t)]` is a quasi-isomorphism.** The map `m ⊗ c ↦ m · pr_*(c)` is a
homotopy inverse over the ground ring: its composite with `m ↦ m ⊗ [(1, t)]` is the identity of
`M`, and the other composite is the push-forward onto the slice at time `t`, homotopic to the
identity through the prism of an equivariant homotopy. -/
theorem isQuasiIso_tensorCylinderPoint
    {M : DGRightModuleCat.{w, max v w, max v w uM} (cubicalChain_isDGAlgebra G' R)} {t : I}
    {f : G →ₜ* G'} (hf : ∀ g, H (t, g) = f g) :
    DGRightModuleHom.IsQuasiIso (tensorCylinderPoint.{u, v, w, uM} H M hf) := by
  refine DGRightModuleHom.isQuasiIso_of_homotopyInverse _
    ((restrictScalarsEquiv (cubicalChainDGAlgHom R f) M).symm.toLinearMap ∘ₗ
      tensorCylinderAct H M) 0 (tensorCylinderHomotopy H M t) (fun y ↦ ?_) (fun x ↦ ?_)
    (fun y ↦ ?_)
  · apply (restrictScalarsEquiv (cubicalChainDGAlgHom R f) M).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, restrictScalarsEquiv_differential,
      LinearEquiv.apply_symm_apply]
    exact differential_tensorCylinderAct H y
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorCylinderPoint_apply,
      tensorCylinderAct_tmul, projectionChain_cylinderPoint, MulOpposite.op_one, one_smul,
      LinearEquiv.symm_apply_apply, LinearMap.zero_apply, map_zero, add_zero, LinearMap.zero_apply,
      add_zero]
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorCylinderPoint_apply,
      LinearEquiv.apply_symm_apply]
    exact tmul_tensorCylinderAct H t y

/-- **Tensoring with `[(1, t)]` is natural** in the module. -/
theorem tensorCylinderPoint_naturality
    {M : DGRightModuleCat.{w, max v w, max v w uM} (cubicalChain_isDGAlgebra G' R)} {t : I}
    {f : G →ₜ* G'} (hf : ∀ g, H (t, g) = f g)
    {N : DGRightModuleCat.{w, max v w, max v w uM} (cubicalChain_isDGAlgebra G' R)}
    (φ : M ⟶ N) :
    (DGRightModuleCat.restrictScalars (cubicalChainDGAlgHom R f)).map φ ≫
        tensorCylinderPoint.{u, v, w, uM} H N hf =
      tensorCylinderPoint.{u, v, w, uM} H M hf ≫
        tensorBimoduleMap φ (𝟙 (cylinderBimodule H R)) :=
  DGRightModuleCat.hom_ext fun x ↦ by
    rw [DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply, tensorCylinderPoint_apply,
      tensorCylinderPoint_apply, tensorBimoduleMap_tmul, DGBimoduleCat.id_apply,
      restrictScalars_map_apply]

end Tensor


section Derived

open DGRightModuleCat DGRightModuleCat.DerivedCategory

variable [ContinuousMul G] [ContinuousMul G'] (R : Type w) [CommRing R]

/-- **Tensoring with `[(1, t)]` as a natural transformation** from restriction of scalars along the
homomorphism `f` at an end `t` of `H` to tensoring with the chains of the cylinder. -/
def tensorCylinderPointNatTrans {t : I} {f : G →ₜ* G'} (hf : ∀ g, H (t, g) = f g) :
    DGRightModuleCat.restrictScalars.{w, max u w, max v w, max v w uM}
        (cubicalChainDGAlgHom R f) ⟶
      tensorBimoduleFunctor.{w, max v w, max u w, max v w uM, max v w}.flip.obj
        (cylinderBimodule H R) where
  app M := tensorCylinderPoint.{u, v, w, uM} H M hf
  naturality _ _ φ := tensorCylinderPoint_naturality H hf φ

/-- The components of `TauCeti.MonoidHomotopy.tensorCylinderPointNatTrans` are
`TauCeti.MonoidHomotopy.tensorCylinderPoint`. -/
@[simp]
theorem tensorCylinderPointNatTrans_app {t : I} {f : G →ₜ* G'} (hf : ∀ g, H (t, g) = f g)
    (M : DGRightModuleCat.{w, max v w, max v w uM} (cubicalChain_isDGAlgebra G' R)) :
    (tensorCylinderPointNatTrans.{u, v, w, uM} H R hf).app M =
      tensorCylinderPoint.{u, v, w, uM} H M hf :=
  (rfl)

/-- On derived categories, restriction along the homomorphism at an end of `H` is isomorphic to
tensoring with the chains of the cylinder, through `m ↦ m ⊗ [(1, t)]`. -/
private def restrictScalarsQIsoTensorCylinder {t : I} {f : G →ₜ* G'} (hf : ∀ g, H (t, g) = f g) :
    DGRightModuleCat.restrictScalars.{w, max u w, max v w, max v w uM}
          (cubicalChainDGAlgHom R f) ⋙ Q (cubicalChain_isDGAlgebra G R) ≅
      tensorBimoduleFunctor.{w, max v w, max u w, max v w uM, max v w}.flip.obj
          (cylinderBimodule H R) ⋙ Q (cubicalChain_isDGAlgebra G R) :=
  haveI : ∀ M, IsIso ((Functor.whiskerRight (tensorCylinderPointNatTrans.{u, v, w, uM} H R hf)
      (Q (cubicalChain_isDGAlgebra G R))).app M) := fun _ ↦
    (isIso_Q_map_iff_isQuasiIso _ _).2 (isQuasiIso_tensorCylinderPoint.{u, v, w, uM} H hf)
  haveI := NatIso.isIso_of_isIso_app
    (Functor.whiskerRight (tensorCylinderPointNatTrans.{u, v, w, uM} H R hf)
      (Q (cubicalChain_isDGAlgebra G R)))
  asIso (Functor.whiskerRight (tensorCylinderPointNatTrans.{u, v, w, uM} H R hf)
    (Q (cubicalChain_isDGAlgebra G R)))

/-- **Homotopic monoid homomorphisms induce isomorphic derived restrictions**: for a homotopy `H`
from `f₀` to `f₁ : G →ₜ* G'` through monoid homomorphisms, derived restriction of scalars along the
induced morphisms of DG algebras `C^□_*(G; R) → C^□_*(G'; R)` are naturally isomorphic, through
the zigzag `M|_{f₀} → M ⊗ C_*(G' × I) ← M|_{f₁}` of quasi-isomorphisms. -/
def derivedRestrictScalarsIso :
    DerivedCategory.restrictScalars.{w, max u w, max v w, max v w uM}
        (cubicalChainDGAlgHom R f₀) ≅
      DerivedCategory.restrictScalars.{w, max u w, max v w, max v w uM}
        (cubicalChainDGAlgHom R f₁) :=
  Localization.liftNatIso (Q (cubicalChain_isDGAlgebra G' R)) (quasiIsos _) _ _ _ _
    (restrictScalarsQIsoTensorCylinder.{u, v, w, uM} H R (fun g ↦ H.apply_zero g) ≪≫
      (restrictScalarsQIsoTensorCylinder.{u, v, w, uM} H R (fun g ↦ H.apply_one g)).symm)

/-- **A contraction through monoid endomorphisms makes the cubical chains a model of the ground
ring**: if the identity of `G` is joined to the trivial homomorphism by a homotopy through monoid
homomorphisms, then derived restriction along the augmentation `C^□_*(G; R) → R` is an equivalence
from the derived category of DG modules over `R`, the chain complexes, to the derived category of
right DG modules over `C^□_*(G; R)`. Its inverse is derived restriction along the unit
`R → C^□_*(G; R)`: the augmentation retracts the unit, and the unit followed by the augmentation
is induced by the trivial homomorphism (`TauCeti.cubicalChainDGAlgHom_one`), whose derived
restriction is that of the identity (`TauCeti.MonoidHomotopy.derivedRestrictScalarsIso`). -/
def augmentationDerivedEquivalence
    (H : MonoidHomotopy (1 : G →ₜ* G) (ContinuousMonoidHom.id G)) :
    DerivedCategory.{w, w, max u w uM} (isDGAlgebra_trivialGrading R) ≌
      DerivedCategory.{w, max u w, max u w uM} (cubicalChain_isDGAlgebra G R) :=
  CategoryTheory.Equivalence.mk (DerivedCategory.restrictScalars (cubicalChainAugmentation G R))
    (DerivedCategory.restrictScalars (cubicalChain_isDGAlgebra G R).unitHom)
    (DerivedCategory.restrictScalarsId.symm ≪≫
      eqToIso (congrArg DerivedCategory.restrictScalars
        (cubicalChainAugmentation G R).comp_unitHom.symm) ≪≫
      DerivedCategory.restrictScalarsComp _ _)
    ((DerivedCategory.restrictScalarsComp _ _).symm ≪≫
      eqToIso (congrArg DerivedCategory.restrictScalars (cubicalChainDGAlgHom_one R).symm) ≪≫
      derivedRestrictScalarsIso.{u, u, w, uM} H R ≪≫
      eqToIso (congrArg DerivedCategory.restrictScalars cubicalChainDGAlgHom_id) ≪≫
      DerivedCategory.restrictScalarsId)

/-- The functor of `TauCeti.MonoidHomotopy.augmentationDerivedEquivalence` is derived restriction
along the augmentation. -/
@[simp]
theorem augmentationDerivedEquivalence_functor
    (H : MonoidHomotopy (1 : G →ₜ* G) (ContinuousMonoidHom.id G)) :
    (augmentationDerivedEquivalence.{u, w, uM} R H).functor =
      DerivedCategory.restrictScalars (cubicalChainAugmentation G R) :=
  (rfl)

/-- The inverse of `TauCeti.MonoidHomotopy.augmentationDerivedEquivalence` is derived restriction
along the unit. -/
@[simp]
theorem augmentationDerivedEquivalence_inverse
    (H : MonoidHomotopy (1 : G →ₜ* G) (ContinuousMonoidHom.id G)) :
    (augmentationDerivedEquivalence.{u, w, uM} R H).inverse =
      DerivedCategory.restrictScalars (cubicalChain_isDGAlgebra G R).unitHom :=
  (rfl)

end Derived

end MonoidHomotopy

end TauCeti
