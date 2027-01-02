/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Topology.Instances.AddCircle.Torus

/-!
# The fundamental group of a torus

Combining the product formula for fundamental groups
(`FundamentalGroup.prodMulEquiv`, `FundamentalGroup.piMulEquiv`) with the circle computation
`π₁(AddCircle p) ≃* Multiplicative ℤ` (`AddCircle.fundamentalGroupMulEquivZero`)
gives the fundamental group of a torus. For a finite product of circles this is the free
abelian group `(Multiplicative ℤ)ᵏ`; in particular the standard two-torus
`AddCircle p × AddCircle q` has fundamental group `Multiplicative ℤ × Multiplicative ℤ`.
For the torus `S¹ × S¹` of unit complex numbers, at any base point, the same identification is
given by the degrees of the two coordinate loops (`TauCeti.torusFundamentalGroupMulEquiv`).

## Main declarations

* `AddCircle.prodFundamentalGroupMulEquiv`:
  `π₁(AddCircle p × AddCircle q, (x, y)) ≃* Multiplicative ℤ × Multiplicative ℤ`.
* `AddCircle.piFundamentalGroupMulEquiv`:
  `π₁(Π i, AddCircle (p i), x) ≃* Π i, Multiplicative ℤ`, the fundamental group of a torus.
* `AddCircle.prodFundamentalGroupMulEquivZero`,
  `AddCircle.piFundamentalGroupMulEquivZero`: the basepoint-`0` specialisations.
* `AddCircle.piFundamentalGroupMulEquivZero_torusLoop`: the straight loop `TauCeti.torusLoop p n`
  winding `n i` times around the `i`-th circle is sent to `n`.
* `AddCircle.piFundamentalGroupMulEquivZero_mapOfEq_smulVecHom`: integral matrices act on
  winding vectors by matrix multiplication.
* `TauCeti.torusFundamentalGroupMulEquiv`: `π₁(S¹ × S¹, x) ≃* ℤ × ℤ`, and
  `TauCeti.torusFundamentalGroupMulEquiv_fromPath`: a loop goes to the degrees of its
  coordinate loops.
-/

public section

open Path.Homotopic

noncomputable section

namespace AddCircle

/-- The fundamental group of the two-torus `AddCircle p × AddCircle q`, based at any point
`(x, y)` with chosen lifts `ex`, `ey`, is `Multiplicative ℤ × Multiplicative ℤ`, for nonzero
real periods `p` and `q`. The forward map records, in each coordinate, the integer the
corresponding projected loop winds around that circle. -/
def prodFundamentalGroupMulEquiv {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    {x : AddCircle p} {y : AddCircle q}
    (ex : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) (ey : ((↑) : ℝ → AddCircle q) ⁻¹' {y}) :
    FundamentalGroup (AddCircle p × AddCircle q) (x, y) ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  (FundamentalGroup.prodMulEquiv x y).trans
    ((fundamentalGroupMulEquiv p hp ex).prodCongr (fundamentalGroupMulEquiv q hq ey))

@[simp]
theorem prodFundamentalGroupMulEquiv_apply {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    {x : AddCircle p} {y : AddCircle q}
    (ex : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) (ey : ((↑) : ℝ → AddCircle q) ⁻¹' {y})
    (γ : FundamentalGroup (AddCircle p × AddCircle q) (x, y)) :
    prodFundamentalGroupMulEquiv hp hq ex ey γ =
      (fundamentalGroupMulEquiv p hp ex
          (FundamentalGroup.map (ContinuousMap.fst : C(AddCircle p × AddCircle q, _)) (x, y) γ),
        fundamentalGroupMulEquiv q hq ey
          (FundamentalGroup.map (ContinuousMap.snd : C(AddCircle p × AddCircle q, _)) (x, y) γ)) :=
  congrArg ((fundamentalGroupMulEquiv p hp ex).prodCongr (fundamentalGroupMulEquiv q hq ey))
    (FundamentalGroup.prodMulEquiv_apply x y γ)

@[simp]
theorem prodFundamentalGroupMulEquiv_symm_apply {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    {x : AddCircle p} {y : AddCircle q}
    (ex : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) (ey : ((↑) : ℝ → AddCircle q) ⁻¹' {y})
    (mn : Multiplicative ℤ × Multiplicative ℤ) :
    (prodFundamentalGroupMulEquiv hp hq ex ey).symm mn =
      CategoryTheory.End.of (prod ((fundamentalGroupMulEquiv p hp ex).symm mn.1).asHom
        ((fundamentalGroupMulEquiv q hq ey).symm mn.2).asHom) :=
  FundamentalGroup.prodMulEquiv_symm_apply x y
    (((fundamentalGroupMulEquiv p hp ex).prodCongr (fundamentalGroupMulEquiv q hq ey)).symm mn)

/-- The fundamental group of a torus `Π i, AddCircle (p i)`, based at any point `x` with chosen
lifts `e`, is the product `Π i, Multiplicative ℤ`, for a family of nonzero real periods. For a
finite index this is the free abelian group `(Multiplicative ℤ)ᵏ`, i.e. `π₁(Tᵏ) ≅ ℤᵏ`. The
forward map records, in each coordinate, the winding integer of the corresponding projected
loop. -/
def piFundamentalGroupMulEquiv {ι : Type*} {p : ι → ℝ} (hp : ∀ i, p i ≠ 0)
    {x : ∀ i, AddCircle (p i)} (e : ∀ i, ((↑) : ℝ → AddCircle (p i)) ⁻¹' {x i}) :
    FundamentalGroup (∀ i, AddCircle (p i)) x ≃* ∀ _ : ι, Multiplicative ℤ :=
  (FundamentalGroup.piMulEquiv x).trans
    (MulEquiv.piCongrRight fun i => fundamentalGroupMulEquiv (p i) (hp i) (e i))

@[simp]
theorem piFundamentalGroupMulEquiv_apply {ι : Type*} {p : ι → ℝ} (hp : ∀ i, p i ≠ 0)
    {x : ∀ i, AddCircle (p i)} (e : ∀ i, ((↑) : ℝ → AddCircle (p i)) ⁻¹' {x i})
    (γ : FundamentalGroup (∀ i, AddCircle (p i)) x) (i : ι) :
    piFundamentalGroupMulEquiv hp e γ i =
      fundamentalGroupMulEquiv (p i) (hp i) (e i)
        (FundamentalGroup.map (ContinuousMap.eval i) x γ) :=
  congrArg (fundamentalGroupMulEquiv (p i) (hp i) (e i))
    (FundamentalGroup.piMulEquiv_apply x γ i)

@[simp]
theorem piFundamentalGroupMulEquiv_symm_apply {ι : Type*} {p : ι → ℝ} (hp : ∀ i, p i ≠ 0)
    {x : ∀ i, AddCircle (p i)} (e : ∀ i, ((↑) : ℝ → AddCircle (p i)) ⁻¹' {x i})
    (n : ∀ _ : ι, Multiplicative ℤ) : (piFundamentalGroupMulEquiv hp e).symm n =
      CategoryTheory.End.of
        (pi fun i => ((fundamentalGroupMulEquiv (p i) (hp i) (e i)).symm (n i)).asHom) :=
  FundamentalGroup.piMulEquiv_symm_apply x
    ((MulEquiv.piCongrRight fun i => fundamentalGroupMulEquiv (p i) (hp i) (e i)).symm n)

/-- The fundamental group of the two-torus `AddCircle p × AddCircle q`, based at `(0, 0)`, is
`Multiplicative ℤ × Multiplicative ℤ`, for nonzero real periods `p` and `q`. -/
def prodFundamentalGroupMulEquivZero {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    FundamentalGroup (AddCircle p × AddCircle q) (0, 0) ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  prodFundamentalGroupMulEquiv hp hq ⟨0, by simp⟩ ⟨0, by simp⟩

@[simp]
theorem prodFundamentalGroupMulEquivZero_apply {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (γ : FundamentalGroup (AddCircle p × AddCircle q) (0, 0)) :
    prodFundamentalGroupMulEquivZero hp hq γ =
      (fundamentalGroupMulEquivZero p hp
          (FundamentalGroup.map (ContinuousMap.fst : C(AddCircle p × AddCircle q, _)) (0, 0) γ),
        fundamentalGroupMulEquivZero q hq
          (FundamentalGroup.map
            (ContinuousMap.snd : C(AddCircle p × AddCircle q, _)) (0, 0) γ)) := by
  rw [prodFundamentalGroupMulEquivZero, prodFundamentalGroupMulEquiv_apply]
  apply Prod.ext
  · exact (fundamentalGroupMulEquivZero_apply p hp _).symm
  · exact (fundamentalGroupMulEquivZero_apply q hq _).symm

@[simp]
theorem prodFundamentalGroupMulEquivZero_symm_apply {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (mn : Multiplicative ℤ × Multiplicative ℤ) : (prodFundamentalGroupMulEquivZero hp hq).symm mn =
      CategoryTheory.End.of (prod ((fundamentalGroupMulEquivZero p hp).symm mn.1).asHom
        ((fundamentalGroupMulEquivZero q hq).symm mn.2).asHom) := by
  simp [prodFundamentalGroupMulEquivZero]

/-- The fundamental group of a torus `Π i, AddCircle (p i)`, based at `0`, is the product
`Π i, Multiplicative ℤ`, for a family of nonzero real periods. For a finite index this is the
free abelian group `(Multiplicative ℤ)ᵏ`, i.e. `π₁(Tᵏ) ≅ ℤᵏ`. -/
def piFundamentalGroupMulEquivZero {ι : Type*} {p : ι → ℝ} (hp : ∀ i, p i ≠ 0) :
    FundamentalGroup (∀ i, AddCircle (p i)) (fun _ => 0) ≃* ∀ _ : ι, Multiplicative ℤ :=
  piFundamentalGroupMulEquiv hp fun i => ⟨0, by simp⟩

@[simp]
theorem piFundamentalGroupMulEquivZero_apply {ι : Type*} {p : ι → ℝ} (hp : ∀ i, p i ≠ 0)
    (γ : FundamentalGroup (∀ i, AddCircle (p i)) (fun _ => 0)) (i : ι) :
    piFundamentalGroupMulEquivZero hp γ i =
      fundamentalGroupMulEquivZero (p i) (hp i)
        (FundamentalGroup.map (ContinuousMap.eval i) (fun _ => 0) γ) := by
  rw [piFundamentalGroupMulEquivZero, piFundamentalGroupMulEquiv_apply]
  exact (fundamentalGroupMulEquivZero_apply (p i) (hp i) _).symm

@[simp]
theorem piFundamentalGroupMulEquivZero_symm_apply {ι : Type*} {p : ι → ℝ}
    (hp : ∀ i, p i ≠ 0) (n : ∀ _ : ι, Multiplicative ℤ) :
    (piFundamentalGroupMulEquivZero hp).symm n =
      CategoryTheory.End.of
        (pi fun i => ((fundamentalGroupMulEquivZero (p i) (hp i)).symm (n i)).asHom) := by
  simp [piFundamentalGroupMulEquivZero]

/-- The straight loop `TauCeti.torusLoop p n` winds `n i` times around the `i`-th circle: the
fundamental group of the torus based at `0` sends its class to `n`. -/
@[simp]
theorem piFundamentalGroupMulEquivZero_torusLoop {ι : Type*} {p : ι → ℝ} (hp : ∀ i, p i ≠ 0)
    (n : ι → ℤ) :
    piFundamentalGroupMulEquivZero hp
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (TauCeti.torusLoop p n))) =
      fun i => Multiplicative.ofAdd (n i) := by
  funext i
  rw [piFundamentalGroupMulEquivZero, piFundamentalGroupMulEquiv_apply]
  refine (fundamentalGroupMulEquiv_apply_eq_iff (p i) (hp i) ⟨0, by simp⟩ _ _).2 ?_
  rw [toAdd_ofAdd, zero_add]
  -- The `i`-th coordinate of the loop lifts to the segment from `0` to `n i • p i` in `ℝ`.
  let θ : Path (0 : ℝ) (n i • p i) :=
    { toFun t := t * (n i • p i)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine congrArg Subtype.val ((AddCircle.isCoveringMap_coe (p i)).monodromy_eq_of_map_eq
    (ey := ⟨n i • p i, by simp [AddCircle.coe_period]⟩) (Path.Homotopic.Quotient.mk θ) ?_)
  dsimp only [FundamentalGroup.toPath, FundamentalGroup.toArrow, FundamentalGroup.map_apply_asHom,
    FundamentalGroup.fromPath, FundamentalGroup.fromArrow]
  rw [← Path.Homotopic.Quotient.mk_map]
  -- Casting a path class casts its representative, and `Path.cast` and `Path.map` do not change
  -- the underlying function. They are unfolded definitionally rather than by `mk_cast` and
  -- `Path.cast_coe`, because the endpoint proofs supplied by `monodromy_eq_of_map_eq` are fibre
  -- memberships, which `rw` and `simp` cannot see as the endpoint equations `cast` expects.
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => (TauCeti.torusLoop_apply p n t i).symm))

/-- An integral matrix between tori with a common nonzero period acts on the fundamental
groups by multiplying the column of winding numbers. -/
theorem piFundamentalGroupMulEquivZero_mapOfEq_smulVecHom {ι κ : Type*} [Fintype ι]
    {p : ℝ} (hp : p ≠ 0) (A : Matrix κ ι ℤ) (g : FundamentalGroup (ι → AddCircle p) 0) :
    piFundamentalGroupMulEquivZero (fun _ : κ ↦ hp)
        (FundamentalGroup.mapOfEq (ContinuousMap.ofClass (A.smulVecHom (AddCircle p)))
          (by ext; simp) g) =
      fun i ↦ Multiplicative.ofAdd
        (A.mulVec (fun j ↦ (piFundamentalGroupMulEquivZero (fun _ : ι ↦ hp) g j).toAdd) i) := by
  let n := fun j ↦ (piFundamentalGroupMulEquivZero (fun _ : ι ↦ hp) g j).toAdd
  have hg : g = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (TauCeti.torusLoop (fun _ ↦ p) n)) := by
    apply (piFundamentalGroupMulEquivZero (fun _ ↦ hp)).injective
    simp only [piFundamentalGroupMulEquivZero_torusLoop, n, ofAdd_toAdd]
  have hloop : (((TauCeti.torusLoop (fun _ ↦ p) n).map
      (ContinuousMap.ofClass (A.smulVecHom (AddCircle p))).continuous).cast
      (by simp) (by simp)) =
      TauCeti.torusLoop (fun _ ↦ p) (A.mulVec n) := by
    apply Path.ext
    -- Casting endpoints leaves the underlying path unchanged, and mapping composes it.
    exact funext fun t ↦ DFunLike.congr_fun (A.smulVecHom_comp_torusLoop p n) t
  rw [hg, ContinuousMap.mapOfEq_fromPath_mk, hloop,
    piFundamentalGroupMulEquivZero_torusLoop, piFundamentalGroupMulEquivZero_torusLoop]
  simp only [toAdd_ofAdd]

end AddCircle

open FundamentalGroup Multiplicative

namespace TauCeti

/-- **The fundamental group of the torus** `π₁(S¹ × S¹, x) ≃* ℤ × ℤ` (written
multiplicatively), at any base point `x`: a loop goes to the degrees of its two coordinate
loops. -/
def torusFundamentalGroupMulEquiv (x : Circle × Circle) :
    FundamentalGroup (Circle × Circle) x ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (prodMulEquiv x.1 x.2).trans
    ((Circle.fundamentalGroupMulEquiv x.1).prodCongr (Circle.fundamentalGroupMulEquiv x.2))

/-- The class of a loop goes to the degrees of its coordinate loops. -/
theorem torusFundamentalGroupMulEquiv_fromPath {x : Circle × Circle} (γ : Path x x) :
    torusFundamentalGroupMulEquiv x (fromPath (Path.Homotopic.Quotient.mk γ)) =
      (ofAdd (Circle.degree (γ.map continuous_fst)),
        ofAdd (Circle.degree (γ.map continuous_snd))) := by
  rw [torusFundamentalGroupMulEquiv, MulEquiv.trans_apply, prodMulEquiv_apply,
    TauCeti.FundamentalGroup.map_fromPath, TauCeti.FundamentalGroup.map_fromPath]
  exact Prod.ext (Circle.fundamentalGroupMulEquiv_fromPath _)
    (Circle.fundamentalGroupMulEquiv_fromPath _)

end TauCeti

end
