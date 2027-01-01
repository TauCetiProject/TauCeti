/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.IntLinear
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.FundamentalGroup
public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.Instances.AddCircle.GraphCircle

/-!
# The first homology of a torus, naturally in integer matrices

For a family of nonzero periods `p : ι → ℝ`, the first singular homology group with integer
coefficients of the torus `Tⁱ = ∀ i, AddCircle (p i)` is `ι → ℤ`
(`TauCeti.torusFirstHomologyEquiv`). The isomorphism is the composite of the Hurewicz isomorphism
`H₁(Tⁱ; ℤ) ≅ π₁(Tⁱ, 0)ᵃᵇ` (`TauCeti.HurewiczOne.hurewiczHomologyAddEquiv`) with the computation
`π₁(Tⁱ, 0) ≅ ℤⁱ` (`AddCircle.piFundamentalGroupMulEquivZero`), the fundamental group being already
commutative. It sends the class of the straight loop `TauCeti.torusLoop p n`, which winds `n i`
times around the `i`-th circle, to `n` (`TauCeti.torusFirstHomologyEquiv_loopClass`). Here `ι` may
be infinite. For finite `ι` the group `ι → ℤ` is free on the classes of the coordinate circles; for
infinite `ι` it is not free.

For a common period `p` and finite `ι`, an integer matrix `A : Matrix κ ι ℤ` induces the map of tori
`Matrix.smulVecHom A (AddCircle p) : Tⁱ → Tᵏ`, and under these identifications the map it
induces on first homology is `n ↦ A *ᵥ n`
(`TauCeti.torusFirstHomologyEquiv_homologyMap_smulVecHom`). This is the action of integer matrices
on the first homology of a torus; the higher homology of a torus is the exterior algebra on it,
which is not proved here. The torus is modelled here as a product of
additive circles, on which integer matrices act. The ranks of all homology groups of the
homeomorphic product of unit spheres are computed in `ModuleCat.finrank_singularHomology_torus`.

A space `Y` parametrized by the torus `S¹ × S¹` of unit complex numbers, through a homeomorphism
`e : S¹ × S¹ ≃ₜ Y`, has first homology `ℤ²` (`TauCeti.circleProdFirstHomologyEquiv`): the class of
the `(p, q)` curve `t ↦ e (exp (2πipt), exp (2πiqt))` corresponds to `(p, q)`
(`TauCeti.circleProdFirstHomologyEquiv_torusCurve`). This is the form in which tori appear as
boundaries of solid tori `D² × S¹`.

## Main definitions and results

* `TauCeti.torusFirstHomologyEquiv`: the isomorphism `H₁(Tⁱ; ℤ) ≃ₗ[ℤ] (ι → ℤ)`.
* `TauCeti.torusFirstHomologyEquiv_loopClass`, `TauCeti.torusFirstHomologyEquiv_symm_apply`: the
  class of the straight loop of `n` corresponds to `n`.
* `TauCeti.free_torusFirstHomology`: for finite `ι` and positive periods, `H₁(Tⁱ; ℤ)` is a free
  `ℤ`-module.
* `TauCeti.loopClass_eq_loopClass_torusLoop_of_lift`: a loop at `0` lifting to a path in `ι → ℝ`
  from `0` to `fun i ↦ n i * p i` is homologous to the straight loop of `n`.
* `TauCeti.loopClass_eq_loopClass_torusLoop_of_lift_of_sub_eq`: the same for a loop at any base
  point, lifting to a path `L` with `L 1 - L 0 = fun i ↦ n i * p i`.
* `TauCeti.loopClass_trans_symm_eq_loopClass_torusLoop`: the image of the segment from `0` to `u`
  followed by the image of the segment from `0` to `t` run backwards is homologous to the straight
  loop of `k` when `u - t = fun i ↦ k i * p i`.
* `TauCeti.torusFirstHomologyEquiv_homologyMap_smulVecHom`: naturality in integer matrices, for
  finite `ι`.
* `TauCeti.torusFirstHomologyEquiv_conj_singularHomologyMap_smulVecHom`,
  `Matrix.det_singularHomologyMap_smulVecHom`: for a finite square integer matrix `A`, the map
  `x ↦ A • x` acts on `H₁(Tⁱ; ℤ) ≅ ℤⁱ` by `A`, with determinant `det A`.
* `TauCeti.loopClass_graphCircleLoop`, `TauCeti.torusFirstHomologyEquiv_graphCircleLoop`: the graph
  `t ↦ (t, g t)` of a continuous function on the circle with `g 0 = 0` is homologous to the straight
  loop of direction `(1, 0)`, of class `(1, 0)`.
* `TauCeti.torusFirstHomology_addMonoidHom_ext`, `TauCeti.torusFirstHomologyAddMonoidHomEquiv`:
  for finite `ι`, a homomorphism out of `H₁(Tⁱ; ℤ)` is determined by its values on the classes of
  the coordinate circles, and these values can be prescribed freely: `Hom(H₁(Tⁱ; ℤ), A) ≃ Aⁱ`.
* `TauCeti.circleProdFirstHomologyEquiv`, `TauCeti.circleProdFirstHomologyEquiv_torusCurve`: the
  isomorphism `H₁(Y; ℤ) ≃ₗ[ℤ] ℤ²` of a space parametrized by `S¹ × S¹`, sending the class of the
  `(p, q)` curve `TauCeti.torusCurve p q` to `(p, q)`.

* `TauCeti.torusClass`: the class of an integer-winding curve on `S¹ × S¹`, with its
  coordinates, decomposition into the coordinate curves, and induced-map formula.
* `ContinuousMap.singularHomologyMap_torusClass_eq_of_apply_torusCurve`: maps agreeing along two
  torus curves send their classes to the same class.
* `ContinuousMap.exists_singularHomologyMap_prodMap_torusClass_zero_one`: reparametrizing the second
  circle keeps the `(0, 1)` curve a `(0, q)` curve.

## References

* A. Hatcher, *Algebraic Topology*, Theorem 2A.1 for the Hurewicz isomorphism in degree one, and
  Proposition 1.12 for the fundamental group of a product.
-/

public section

noncomputable section

open ContinuousMap (singularHomologyMap)

open CategoryTheory Matrix TauCeti.HurewiczOne

namespace TauCeti

variable {ι : Type} (p : ι → ℝ) (hp : ∀ i, p i ≠ 0)

/-- The first singular homology group with integer coefficients of the torus
`∀ i, AddCircle (p i)` is `ι → ℤ`. -/
def torusFirstHomologyEquiv :
    ((singularChains ℤ).obj (TopCat.of (∀ i, AddCircle (p i)))).homology 1 ≃ₗ[ℤ] (ι → ℤ) :=
  ((hurewiczHomologyAddEquiv (X := TopCat.of (∀ i, AddCircle (p i))) 0 (.refl ℤ)).symm.trans
    (AddEquiv.toMultiplicativeRight.symm
      ((AddCircle.piFundamentalGroupMulEquivZero hp).abelianizationCongr.trans
        (Group.Abelianization.equivOfComm.symm.trans
          (MulEquiv.funMultiplicative ι ℤ).symm)))).toIntLinearEquiv

/-- The class of the straight loop `TauCeti.torusLoop p n` corresponds to `n`. -/
theorem torusFirstHomologyEquiv_loopClass (n : ι → ℤ) :
    torusFirstHomologyEquiv p hp
        (H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (∀ i, AddCircle (p i)))
          (torusLoop p n))) = n := by
  have h := (AddEquiv.symm_apply_eq _).2
    (hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of (∀ i, AddCircle (p i))) (.refl ℤ)
      (torusLoop p n)).symm
  rw [torusFirstHomologyEquiv, AddEquiv.coe_toIntLinearEquiv, AddEquiv.trans_apply, h]
  funext i
  simp

/-- The inverse of `TauCeti.torusFirstHomologyEquiv` sends `n` to the class of the straight loop
`TauCeti.torusLoop p n`, which winds `n i` times around the `i`-th circle. -/
theorem torusFirstHomologyEquiv_symm_apply (n : ι → ℤ) :
    (torusFirstHomologyEquiv p hp).symm n =
      H₁AddEquivHomology ℤ _
        (loopClass ℤ (X := TopCat.of (∀ i, AddCircle (p i))) (torusLoop p n)) := by
  rw [LinearEquiv.symm_apply_eq, torusFirstHomologyEquiv_loopClass]

/-- The first integral homology of a finite-dimensional torus with positive periods is a free
`ℤ`-module. -/
instance free_torusFirstHomology [Finite ι] [∀ i, Fact (0 < p i)] :
    Module.Free ℤ (((singularChains ℤ).obj (TopCat.of (∀ i, AddCircle (p i)))).homology 1) :=
  .of_equiv (torusFirstHomologyEquiv p fun i ↦ (Fact.out : 0 < p i).ne').symm

variable {p} in
/-- **A loop of the torus is homologous to the straight loop with the same lift.** A loop of the
torus `∀ i, AddCircle (p i)` at `0` that lifts to a path in `ι → ℝ` from `0` to
`fun i ↦ n i * p i` is homologous to the straight loop `TauCeti.torusLoop p n`: the two lifts are
homotopic, since `ι → ℝ` is simply connected. -/
theorem loopClass_eq_loopClass_torusLoop_of_lift (R : Type) [Ring R] {n : ι → ℤ}
    {γ : Path (0 : ∀ i, AddCircle (p i)) 0} (L : Path (0 : ι → ℝ) fun i ↦ n i * p i)
    (hL : ∀ s, γ s = fun i ↦ (L s i : AddCircle (p i))) :
    loopClass R (X := TopCat.of (∀ i, AddCircle (p i))) γ = loopClass R (torusLoop p n) := by
  rw [loopClass_eq_iff]
  let π : C(ι → ℝ, ∀ i, AddCircle (p i)) := ⟨fun u i ↦ (u i : AddCircle (p i)), by fun_prop⟩
  let S := Path.segment (0 : ι → ℝ) fun i ↦ n i * p i
  have hhom : Path.Homotopic (L.map π.continuous) (S.map π.continuous) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map π
  have e₁ : γ.toContinuousMap = (L.map π.continuous).toContinuousMap := ContinuousMap.ext hL
  have e₂ : (torusLoop p n).toContinuousMap = (S.map π.continuous).toContinuousMap := by
    ext s i : 2
    simp [π, S, Path.segment_apply, AffineMap.lineMap_apply_module, zsmul_eq_mul]
  rw [e₁, e₂]
  exact pathChain_sub_mem_boundaries₁_of_homotopy R hhom.some

variable {p} in
/-- **A loop of the torus is homologous to the straight loop with the same displacement.** A loop
of the torus `∀ i, AddCircle (p i)`, at any base point, that lifts to a path `L` in `ι → ℝ` with
`L 1 - L 0 = fun i ↦ n i * p i` is homologous to the straight loop `TauCeti.torusLoop p n`. This is
`TauCeti.loopClass_eq_loopClass_torusLoop_of_lift` for loops not based at `0`. -/
theorem loopClass_eq_loopClass_torusLoop_of_lift_of_sub_eq (R : Type) [Ring R] {n : ι → ℤ}
    {x : ∀ i, AddCircle (p i)} {γ : Path x x} (L : C(unitInterval, ι → ℝ))
    (hL : ∀ s, γ s = fun i ↦ (L s i : AddCircle (p i)))
    (hn : L 1 - L 0 = fun i ↦ n i * p i) :
    loopClass R (X := TopCat.of (∀ i, AddCircle (p i))) γ = loopClass R (torusLoop p n) := by
  -- Conjugate `γ` by the image `q` of the segment from `0` to `L 0`, a path from `0` to `x`.
  have hx : x = fun i ↦ (L 0 i : AddCircle (p i)) := by rw [← hL 0, γ.source]
  let q : Path (0 : ∀ i, AddCircle (p i)) x :=
    { toFun s i := ((s * L 0 i : ℝ) : AddCircle (p i))
      continuous_toFun := by fun_prop
      source' := by ext i; simp
      target' := by rw [hx]; ext i; simp }
  -- Conjugation does not change the homology class.
  rw [← loopClass_trans_trans_symm (X := TopCat.of (∀ i, AddCircle (p i))) q γ]
  -- The conjugated loop is based at `0` and lifts to the path from `0` to `L 0`, on along `L`,
  -- and back by `L 0`, ending at `L 1 - L 0`.
  let Lp : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
  refine loopClass_eq_loopClass_torusLoop_of_lift R
    (((Path.segment 0 (L 0)).trans (Lp.trans (Path.segment (L 1) (L 1 - L 0)))).cast rfl
      hn.symm) fun s ↦ ?_
  ext i
  simp only [Path.cast_coe, Path.trans_apply, Path.symm_apply, Function.comp_apply]
  split_ifs
  · simp [q, Path.segment_apply, AffineMap.lineMap_apply_module]
  · exact congrFun (hL _) i
  · -- the two points differ by `L 1 - L 0 = p n`
    simp only [q, Path.coe_mk_mk, Path.segment_apply, AffineMap.lineMap_apply_module,
      unitInterval.coe_symm_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨-n i, ?_⟩
    have hni := congrFun hn i
    rw [Pi.sub_apply] at hni
    rw [zsmul_eq_mul, Int.cast_neg]
    linear_combination hni

variable {p} in
/-- **A loop made of two straight segments.** The loop of the torus `∀ i, AddCircle (p i)` that runs
from `0` to `x` along the image `q'` of the segment from `0` to `u` and comes back along the image
`q` of the segment from `0` to `t` is homologous to the straight loop `TauCeti.torusLoop p k` when
`u - t = fun i ↦ k i * p i`: it lifts to the path in `ι → ℝ` from `0` to `u` and on to `u - t`. -/
theorem loopClass_trans_symm_eq_loopClass_torusLoop (R : Type) [Ring R]
    {x : ∀ i, AddCircle (p i)} (q q' : Path 0 x) {t u : ι → ℝ} {k : ι → ℤ}
    (hq : ∀ s : unitInterval, q s = fun i ↦ ((s * t i : ℝ) : AddCircle (p i)))
    (hq' : ∀ s : unitInterval, q' s = fun i ↦ ((s * u i : ℝ) : AddCircle (p i)))
    (hk : u - t = fun i ↦ (k i : ℝ) * p i) :
    loopClass R (X := TopCat.of (∀ i, AddCircle (p i))) (q'.trans q.symm) =
      loopClass R (torusLoop p k) := by
  refine loopClass_eq_loopClass_torusLoop_of_lift R
    (((Path.segment 0 u).trans (Path.segment u (u - t))).cast rfl hk.symm) fun s ↦ ?_
  ext i
  simp only [Path.cast_coe, Path.trans_apply, Path.symm_apply, Function.comp_apply]
  split_ifs
  · simp [hq', Path.segment_apply, AffineMap.lineMap_apply_module]
  · -- the two points differ by `u - t = p k`
    simp only [hq, Path.segment_apply, AffineMap.lineMap_apply_module,
      unitInterval.coe_symm_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨-k i, ?_⟩
    have hki := congrFun hk i
    rw [Pi.sub_apply] at hki
    rw [zsmul_eq_mul, Int.cast_neg]
    linear_combination hki

/-- **The first homology of a torus is natural in integer matrices.** Let `ι` be finite. Under the
identifications `H₁(Tⁱ; ℤ) ≅ ℤⁱ` of `TauCeti.torusFirstHomologyEquiv`, the map induced on first
homology by the
map of tori `Matrix.smulVecHom A (AddCircle p)` is multiplication by the matrix `A`. -/
theorem torusFirstHomologyEquiv_homologyMap_smulVecHom [Fintype ι] {κ : Type} (A : Matrix κ ι ℤ)
    {p : ℝ} (hp : p ≠ 0) (x : ((singularChains ℤ).obj (TopCat.of (ι → AddCircle p))).homology 1) :
    torusFirstHomologyEquiv (fun _ : κ ↦ p) (fun _ ↦ hp)
        ((HomologicalComplex.homologyMap ((singularChains ℤ).map
          (TopCat.ofHom
            (ContinuousMap.ofClass (A.smulVecHom (AddCircle p))))) 1).hom x) =
      A *ᵥ torusFirstHomologyEquiv (fun _ : ι ↦ p) (fun _ ↦ hp) x := by
  obtain ⟨n, rfl⟩ := (torusFirstHomologyEquiv (fun _ : ι ↦ p) (fun _ ↦ hp)).symm.surjective x
  rw [torusFirstHomologyEquiv_symm_apply, homologyMap_H₁AddEquivHomology_loopClass]
  -- The image of the straight loop of `n` is the straight loop of `A *ᵥ n`, based at the image
  -- of `0`; loops with the same underlying map have the same homology class. The underlying map
  -- of `Path.map` is the composite (`Path.map_coe`), so its chain is that of the composite.
  have h : loopClass ℤ ((torusLoop (fun _ : ι ↦ p) n).map
      (TopCat.ofHom
        (ContinuousMap.ofClass (A.smulVecHom (AddCircle p)))).hom.continuous) =
      loopClass ℤ (X := TopCat.of (κ → AddCircle p)) (torusLoop (fun _ ↦ p) (A *ᵥ n)) := by
    rw [loopClass_eq_iff,
      sub_eq_zero.2 (congrArg (pathChain ℤ) (smulVecHom_comp_torusLoop A p n))]
    exact zero_mem _
  rw [h, torusFirstHomologyEquiv_loopClass, torusFirstHomologyEquiv_loopClass]

/-- **The first homology of a torus under a square integer matrix.** Let `ι` be finite. Under the
identification `H₁(Tⁱ; ℤ) ≅ ℤⁱ` of `TauCeti.torusFirstHomologyEquiv`, the map `x ↦ A • x` of the
torus
`Tⁱ = ι → ℝ / pℤ` acts on first homology by the linear map `Matrix.toLin' A`. -/
theorem torusFirstHomologyEquiv_conj_singularHomologyMap_smulVecHom [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {p : ℝ} (hp : p ≠ 0) :
    (torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ hp).conj
        (singularHomologyMap ℤ 1 (A.smulVecHom (AddCircle p)).toContinuousMap) =
      toLin' A := by
  refine LinearMap.ext fun v ↦ ?_
  have hv := torusFirstHomologyEquiv_homologyMap_smulVecHom A hp
    ((torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ hp).symm v)
  rw [LinearEquiv.apply_symm_apply] at hv
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    toLin'_apply', mulVecLin_apply]
  exact hv

/-- For finite `ι`, an integer matrix `A : Matrix ι ι ℤ` acts on `H₁(Tⁱ; ℤ) ≅ ℤⁱ` by `A` through the
map `x ↦ A • x` of the torus `Tⁱ = ι → ℝ / pℤ`, so the determinant of this action is `det A`. -/
theorem _root_.Matrix.det_singularHomologyMap_smulVecHom [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {p : ℝ} (hp : p ≠ 0) :
    LinearMap.det (singularHomologyMap ℤ 1 (A.smulVecHom (AddCircle p)).toContinuousMap) =
      A.det := by
  rw [← det_mulVecLin, ← toLin'_apply',
    ← torusFirstHomologyEquiv_conj_singularHomologyMap_smulVecHom A hp, LinearEquiv.conj_apply,
    LinearMap.comp_assoc, LinearMap.det_conj]

/-- **A graph loop is homologous to the straight loop of direction `(1, 0)`.** The graph
`t ↦ (t, g t)` in `ℝ² / ℤ²` of a continuous function `g` on the circle with `g 0 = 0`
(`TauCeti.graphCircleLoop`) lifts to the path `t ↦ (t, g t)` in `ℝ²` from `0` to `(1, 0)`. -/
theorem loopClass_graphCircleLoop (R : Type) [Ring R] (g : C(UnitAddCircle, ℝ)) (h0 : g 0 = 0) :
    loopClass R (X := TopCat.of (UnitAddTorus (Fin 2))) (graphCircleLoop g h0) =
      loopClass R (torusLoop (fun _ : Fin 2 ↦ (1 : ℝ)) ![1, 0]) :=
  loopClass_eq_loopClass_torusLoop_of_lift (p := fun _ ↦ 1) R (graphCircleLift g h0)
    (graphCircleLoop_eq_coe_graphCircleLift g h0)

/-- **The class of a graph loop.** Under `H₁(ℝ² / ℤ²; ℤ) ≅ ℤ²`, the graph `t ↦ (t, g t)` of a
continuous function `g` on the circle with `g 0 = 0` has class `(1, 0)`, the class of the straight
circle of direction `(1, 0)`. -/
theorem torusFirstHomologyEquiv_graphCircleLoop (g : C(UnitAddCircle, ℝ)) (h0 : g 0 = 0) :
    torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
        (H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (UnitAddTorus (Fin 2)))
          (graphCircleLoop g h0))) = ![1, 0] := by
  rw [loopClass_graphCircleLoop, torusFirstHomologyEquiv_loopClass]

/-! ### Homomorphisms out of the first homology of a torus -/

section AddMonoidHom

variable [DecidableEq ι] {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A]

/-- **A homomorphism out of the first homology of a torus is determined by the coordinate
circles.** For finite `ι`, two homomorphisms `H₁(Tⁱ; ℤ) → A` agree as soon as they agree on the
classes of the
straight loops `TauCeti.torusLoop p (Pi.single i 1)` around the coordinate circles. -/
theorem torusFirstHomology_addMonoidHom_ext [Finite ι]
    {f g : ((singularChains ℤ).obj (TopCat.of (∀ i, AddCircle (p i)))).homology 1 →+ A}
    (h : ∀ i, f ((torusFirstHomologyEquiv p hp).symm (Pi.single i 1)) =
      g ((torusFirstHomologyEquiv p hp).symm (Pi.single i 1))) : f = g := by
  -- Read `f` and `g` as `ℤ`-linear maps for the module structure of the homology group, and
  -- compare them on the basis carried over from the standard basis of `ι → ℤ`.
  exact intLinearMapAddEquivAddMonoidHom.symm.injective <|
    ((Pi.basisFun ℤ ι).map (torusFirstHomologyEquiv p hp).symm).ext fun i ↦ by simpa using h i

variable [Fintype ι]

variable (R A) in
/-- **The homomorphisms out of the first homology of a torus are the families of values on the
coordinate circles**: for finite `ι`, `Hom(H₁(Tⁱ; ℤ), A) ≃ Aⁱ`, sending `f` to its values on the
classes of the
straight loops `TauCeti.torusLoop p (Pi.single i 1)`. It is `R`-linear for every `R`-module
structure on `A`. -/
def torusFirstHomologyAddMonoidHomEquiv :
    (((singularChains ℤ).obj (TopCat.of (∀ i, AddCircle (p i)))).homology 1 →+ A) ≃ₗ[R]
      (ι → A) where
  toFun f i := f ((torusFirstHomologyEquiv p hp).symm (Pi.single i 1))
  invFun v := ((Fintype.linearCombination ℤ v).comp
    (torusFirstHomologyEquiv p hp).toLinearMap).toAddMonoidHom
  left_inv f := torusFirstHomology_addMonoidHom_ext p hp fun i ↦ by simp
  right_inv v := funext fun i ↦ by simp
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

@[simp]
theorem torusFirstHomologyAddMonoidHomEquiv_apply
    (f : ((singularChains ℤ).obj (TopCat.of (∀ i, AddCircle (p i)))).homology 1 →+ A) (i : ι) :
    torusFirstHomologyAddMonoidHomEquiv p hp R A f i =
      f ((torusFirstHomologyEquiv p hp).symm (Pi.single i 1)) :=
  (rfl)

/-- The homomorphism with values `v` on the coordinate circles sends the class of `n` to
`∑ i, n i • v i`. -/
@[simp]
theorem torusFirstHomologyAddMonoidHomEquiv_symm_apply (v : ι → A)
    (x : ((singularChains ℤ).obj (TopCat.of (∀ i, AddCircle (p i)))).homology 1) :
    (torusFirstHomologyAddMonoidHomEquiv p hp R A).symm v x =
      ∑ i, torusFirstHomologyEquiv p hp x i • v i :=
  (rfl)

end AddMonoidHom

/-! ### Tori parametrized by `S¹ × S¹` -/

section Parametrized

variable {Y : Type} [TopologicalSpace Y] (e : Circle × Circle ≃ₜ Y)

/-- **The first homology of a torus parametrized by `S¹ × S¹`.** A homeomorphism
`e : S¹ × S¹ ≃ₜ Y` identifies `H₁(Y; ℤ)` with `ℤ²`, the class of the `(p, q)` curve
`t ↦ e (exp (2πipt), exp (2πiqt))` going to `(p, q)`
(`TauCeti.circleProdFirstHomologyEquiv_torusCurve`). It transports the computation
`TauCeti.torusFirstHomologyEquiv` for `ℝ² / ℤ²` along `e` and
`TauCeti.circleProdHomeomorphUnitAddTorus`. -/
def circleProdFirstHomologyEquiv :
    ((singularChains ℤ).obj (TopCat.of Y)).homology 1 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (HomologicalComplex.homologyMapIso
    ((singularChains ℤ).mapIso
      (TopCat.isoOfHomeo (e.symm.trans circleProdHomeomorphUnitAddTorus))) 1).toLinearEquiv.trans
    (torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero)

/-- The identification of the first homology of a parametrized torus with `ℤ²` pushes a class
forward to `ℝ² / ℤ²` along `e.symm` and `TauCeti.circleProdHomeomorphUnitAddTorus`, then reads it
off by `TauCeti.torusFirstHomologyEquiv`. -/
theorem circleProdFirstHomologyEquiv_apply
    (x : ((singularChains ℤ).obj (TopCat.of Y)).homology 1) :
    circleProdFirstHomologyEquiv e x =
      torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
        ((HomologicalComplex.homologyMap ((singularChains ℤ).map
          (TopCat.isoOfHomeo (e.symm.trans circleProdHomeomorphUnitAddTorus)).hom) 1).hom x) := by
  simp [circleProdFirstHomologyEquiv]

/-- The inverse of the identification of the first homology of a parametrized torus with `ℤ²` reads
`n ∈ ℤ²` as a class of `ℝ² / ℤ²` by `TauCeti.torusFirstHomologyEquiv`, then pushes it forward to
`Y` along `TauCeti.circleProdHomeomorphUnitAddTorus` and `e`. -/
theorem circleProdFirstHomologyEquiv_symm_apply (n : Fin 2 → ℤ) :
    (circleProdFirstHomologyEquiv e).symm n =
      singularHomologyMap ℤ 1 (circleProdHomeomorphUnitAddTorus.symm.trans e).toContinuousMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) :=
  (rfl)

/-- The identification of the first homology of a parametrized torus with `ℤ²` sends the class of
the `(p, q)` curve `t ↦ e (exp (2πipt), exp (2πiqt))` to `(p, q)`. -/
theorem circleProdFirstHomologyEquiv_torusCurve (p q : ℤ) :
    circleProdFirstHomologyEquiv e
        (H₁AddEquivHomology ℤ (TopCat.of Y) (loopClass ℤ ((torusCurve p q).map e.continuous))) =
      ![p, q] := by
  let g : TopCat.of Y ≅ TopCat.of (UnitAddTorus (Fin 2)) :=
    TopCat.isoOfHomeo (e.symm.trans circleProdHomeomorphUnitAddTorus)
  -- The image of the `(p, q)` curve in `ℝ² / ℤ²` is the straight loop of `(p, q)`, based at the
  -- image of `e (1, 1)`; loops with the same underlying map have the same homology class.
  have h : loopClass ℤ (((torusCurve p q).map e.continuous).map g.hom.hom.continuous) =
      loopClass ℤ (X := TopCat.of (Fin 2 → AddCircle (1 : ℝ))) (torusLoop (fun _ ↦ 1) ![p, q]) := by
    rw [loopClass_eq_iff, sub_eq_zero.2 (congrArg (pathChain ℤ) (ContinuousMap.ext fun t ↦ ?_))]
    · exact zero_mem _
    have ht := circleProdHomeomorphUnitAddTorus_exp (p * t) (q * t)
    ext i
    fin_cases i <;> simp_all [g, mul_comm]
  rw [circleProdFirstHomologyEquiv_apply, homologyMap_H₁AddEquivHomology_loopClass g.hom, h,
    torusFirstHomologyEquiv_loopClass]

end Parametrized

/-! ### Classes of curves on the standard torus -/

/-- The class of the `(p, q)` curve of `S¹ × S¹`. -/
def torusClass (p q : ℤ) :
    ((singularChains ℤ).obj (TopCat.of (Circle × Circle))).homology 1 :=
  H₁AddEquivHomology ℤ (TopCat.of (Circle × Circle)) (loopClass ℤ (torusCurve p q))

/-- The class of the `(p, q)` curve is its Hurewicz class in `H₁(S¹ × S¹; ℤ)`. -/
theorem torusClass_def (p q : ℤ) :
    torusClass p q =
      H₁AddEquivHomology ℤ (TopCat.of (Circle × Circle)) (loopClass ℤ (torusCurve p q)) :=
  (rfl)

end TauCeti

namespace ContinuousMap

open TauCeti

/-- The induced map sends the class of a torus curve to the class of its image. -/
theorem singularHomologyMap_torusClass {Y : Type} [TopologicalSpace Y] (g : C(Circle × Circle, Y))
    (p q : ℤ) :
    singularHomologyMap ℤ 1 g (torusClass p q) =
      H₁AddEquivHomology ℤ (TopCat.of Y) (loopClass ℤ ((torusCurve p q).map g.continuous)) :=
  homologyMap_H₁AddEquivHomology_loopClass (TopCat.ofHom g) _

/-- Two maps of the torus which agree along the `(a, b)` curve and the `(c, d)` curve respectively
send the classes of these curves to the same class. -/
theorem singularHomologyMap_torusClass_eq_of_apply_torusCurve {Y : Type} [TopologicalSpace Y]
    (g g' : C(Circle × Circle, Y)) {a b c d : ℤ}
    (hg : ∀ t, g (torusCurve a b t) = g' (torusCurve c d t)) :
    singularHomologyMap ℤ 1 g (torusClass a b) = singularHomologyMap ℤ 1 g' (torusClass c d) := by
  rw [singularHomologyMap_torusClass, singularHomologyMap_torusClass]
  exact congrArg _ (loopClass_eq_of_apply_eq _ _ hg)

end ContinuousMap

namespace TauCeti

/-- The class of the `(p, q)` curve has coordinates `(p, q)` in first homology. -/
@[simp]
theorem circleProdFirstHomologyEquiv_torusClass (p q : ℤ) :
    circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle)) (torusClass p q) = ![p, q] :=
  circleProdFirstHomologyEquiv_torusCurve (Homeomorph.refl _) p q

/-- The identification of the first homology of a torus parametrized by `e : S¹ × S¹ ≃ₜ Y` with
`ℤ²` sends the image under `e` of the class of the `(p, q)` curve to `(p, q)`. -/
@[simp]
theorem circleProdFirstHomologyEquiv_singularHomologyMap_torusClass {Y : Type}
    [TopologicalSpace Y] (e : Circle × Circle ≃ₜ Y) (p q : ℤ) :
    circleProdFirstHomologyEquiv e
      (singularHomologyMap ℤ 1 e.toContinuousMap (torusClass p q)) = ![p, q] := by
  rw [ContinuousMap.singularHomologyMap_torusClass]
  exact circleProdFirstHomologyEquiv_torusCurve e p q

/-- Torus curve classes are equal exactly when their winding numbers are. -/
@[simp]
theorem torusClass_inj {p q p' q' : ℤ} :
    torusClass p q = torusClass p' q' ↔ p = p' ∧ q = q' := by
  rw [← (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).injective.eq_iff,
    circleProdFirstHomologyEquiv_torusClass, circleProdFirstHomologyEquiv_torusClass]
  simp [funext_iff, Fin.forall_fin_two]

/-- An integer multiple of a torus curve class is the class of the multiplied curve. -/
@[simp]
theorem zsmul_torusClass (k p q : ℤ) : k • torusClass p q = torusClass (k * p) (k * q) := by
  apply (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).injective
  rw [map_zsmul, circleProdFirstHomologyEquiv_torusClass, circleProdFirstHomologyEquiv_torusClass]
  ext i
  fin_cases i <;> simp

/-- Every torus curve class is the corresponding integral combination of the coordinate curves. -/
theorem torusClass_eq (p q : ℤ) :
    torusClass p q = p • torusClass 1 0 + q • torusClass 0 1 := by
  apply (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).injective
  rw [map_add, map_zsmul, map_zsmul, circleProdFirstHomologyEquiv_torusClass,
    circleProdFirstHomologyEquiv_torusClass, circleProdFirstHomologyEquiv_torusClass]
  ext i
  fin_cases i <;> simp

/-- Every first integral homology class of the torus is the class of the torus curve whose winding
numbers are its coordinates. -/
theorem torusClass_circleProdFirstHomologyEquiv
    (x : ((singularChains ℤ).obj (TopCat.of (Circle × Circle))).homology 1) :
    torusClass (circleProdFirstHomologyEquiv (Homeomorph.refl _) x 0)
      (circleProdFirstHomologyEquiv (Homeomorph.refl _) x 1) = x := by
  apply (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).injective
  rw [circleProdFirstHomologyEquiv_torusClass]
  ext i
  fin_cases i <;> rfl

/-- Every first integral homology class of the torus is represented by a torus curve. -/
theorem exists_eq_torusClass
    (x : ((singularChains ℤ).obj (TopCat.of (Circle × Circle))).homology 1) :
    ∃ p q : ℤ, x = torusClass p q :=
  ⟨_, _, (torusClass_circleProdFirstHomologyEquiv x).symm⟩

/-- A torus curve has zero first integral homology class exactly when both winding numbers
vanish. -/
@[simp]
theorem torusClass_eq_zero_iff (p q : ℤ) : torusClass p q = 0 ↔ p = 0 ∧ q = 0 := by
  rw [← (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).map_eq_zero_iff,
    circleProdFirstHomologyEquiv_torusClass]
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  ext i
  fin_cases i <;> rfl

/-- Collapsing the second circle of the torus sends the class of the `(p, q)` curve to the class of
the `(p, 0)` curve. -/
theorem singularHomologyMap_prodMk_const_torusClass (p q : ℤ) :
    singularHomologyMap ℤ 1 (ContinuousMap.fst.prodMk (ContinuousMap.const _ 1))
      (torusClass p q) = torusClass p 0 := by
  rw [ContinuousMap.singularHomologyMap_torusClass, torusClass_def]
  congr 1
  refine loopClass_eq_of_apply_eq _ _ fun t ↦ ?_
  rw [Path.map_coe, Function.comp_apply, torusCurve_apply, torusCurve_apply]
  simp

/-- Exchanging the two circles of the torus sends the class of the `(p, q)` curve to the class of
the `(q, p)` curve. -/
@[simp]
theorem singularHomologyMap_prodSwap_torusClass (p q : ℤ) :
    singularHomologyMap ℤ 1 ContinuousMap.prodSwap (torusClass p q) = torusClass q p := by
  rw [ContinuousMap.singularHomologyMap_torusClass, torusClass_def]
  refine congrArg _ (loopClass_eq_of_apply_eq _ _ fun t ↦ ?_)
  rw [Path.map_coe, Function.comp_apply, torusCurve_apply, torusCurve_apply]
  simp

end TauCeti

namespace ContinuousMap

open TauCeti

/-- Reparametrizing the second circle of the torus by a self-map `g` of the circle sends the class
of the `(0, 1)` curve to the class of a `(0, q)` curve: the first winding number stays `0`. -/
theorem exists_singularHomologyMap_prodMap_torusClass_zero_one (g : C(Circle, Circle)) :
    ∃ q : ℤ, singularHomologyMap ℤ 1 ((ContinuousMap.id Circle).prodMap g) (torusClass 0 1) =
      torusClass 0 q := by
  obtain ⟨p, q, hpq⟩ :=
    exists_eq_torusClass (singularHomologyMap ℤ 1 ((ContinuousMap.id Circle).prodMap g)
      (torusClass 0 1))
  refine ⟨q, ?_⟩
  -- Collapsing the second circle absorbs the reparametrization, so it kills the first winding:
  -- the composite of the two maps is the collapse itself, by definition.
  have hp : torusClass p 0 = 0 := by
    rw [← singularHomologyMap_prodMk_const_torusClass p q, ← hpq,
      ← ContinuousMap.singularHomologyMap_comp]
    exact (singularHomologyMap_prodMk_const_torusClass 0 1).trans
      ((torusClass_eq_zero_iff 0 0).2 ⟨rfl, rfl⟩)
  rw [torusClass_eq_zero_iff] at hp
  rw [hpq, hp.1]

end ContinuousMap
