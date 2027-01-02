/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Conformity
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space
public import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.WeakDeriv.LevelSet.FDeriv

/-!
# Sobolev conformity of Lagrange finite element spaces

A function of the Lagrange space `TauCeti.SimplicialMesh.lagrangeSpace` of a simplicial mesh is a
polynomial on each closed cell, hence Lipschitz on each closed cell with a common constant. By the
conformity of piecewise Lipschitz functions it is therefore, for every `1 ≤ p ≤ ∞`, the value of
an element of `W^{1,p}` of the open mesh domain, whose weak gradient is its classical gradient,
and, if it vanishes on the frontier of the mesh region and `p < ∞`, of an element of `W^{1,p}_0`.
This is what makes the Lagrange spaces the discrete spaces of a conforming Galerkin method for
second-order elliptic problems.

The Sobolev functions on an open set `Ω` represented by Lagrange functions form the submodule
`TauCeti.SimplicialMesh.lagrangeSubmoduleW1p` of `W^{1,p}(Ω)`, and those of `W^{1,p}_0(Ω)` form
`TauCeti.SimplicialMesh.lagrangeSubmoduleW1p0`. Both are finite-dimensional, so the Galerkin
problem in them is a square linear system. Since a Lagrange function is determined by its values
almost everywhere on the open mesh domain
(`TauCeti.SimplicialMesh.eq_of_ae_eq_of_mem_lagrangeSpace`), its Sobolev version gives a linear
equivalence between the Lagrange space and `lagrangeSubmoduleW1p`.

## Main results

* `TauCeti.SimplicialMesh.exists_W1p_of_mem_lagrangeSpace`: a Lagrange function is the value of
  an element of `W^{1,p}` of the open mesh domain, with its classical gradient as weak gradient.
* `TauCeti.SimplicialMesh.exists_W1p_of_mem_lagrangeSpace_of_le`: the same on every open subset of
  the open mesh domain.
* `TauCeti.SimplicialMesh.memLp_gradient_of_mem_lagrangeSpace`: the gradient of a Lagrange function
  is in `L^q` of the mesh region for every `q`.
* `TauCeti.SimplicialMesh.gradient_coe_ae_eq_gradient_cellPolynomial`: on a closed cell this
  gradient is almost everywhere the gradient of the cell polynomial.
* `TauCeti.SimplicialMesh.exists_W1p0_of_mem_lagrangeSpace`: for `p < ∞`, a Lagrange function
  vanishing on the frontier of the mesh region is the value of an element of `W^{1,p}_0`.
* `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p`, `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p0`:
  the Lagrange finite element functions in `W^{1,p}(Ω)` and in `W^{1,p}_0(Ω)`, both
  finite-dimensional.
* `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p0_zero`: in dimension `d ≥ 1`, at degree `0` the space
  in `W^{1,p}_0(Ω)` is zero, for every `1 ≤ p ≤ ∞`.
* `TauCeti.SimplicialMesh.lagrangeEquivW1p`: the linear equivalence between the Lagrange space
  and `lagrangeSubmoduleW1p` of the open mesh domain, so that at positive degree the dimension of
  `lagrangeSubmoduleW1p` is the number of global nodes
  (`TauCeti.SimplicialMesh.finrank_lagrangeSubmoduleW1p`).
* `TauCeti.SimplicialMesh.setIntegral_inner_gradient_mul_eq_of_setIntegral_eq`: functions of
  `W^{1,p}_0` with equal cell means have equal derivatives when tested against continuous piecewise
  affine functions.
* `TauCeti.SimplicialMesh.exists_gradient_ae_eq_const_of_mem_lagrangeSpace_one`: the weak gradient
  of a piecewise affine function is constant on every cell.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Theorem 18.8.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 3.3, (3.3.17).
-/

public section

noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d) {k : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- A Lagrange function is Lipschitz on every closed cell of the mesh with one common constant. -/
theorem exists_lipschitzOnWith_of_mem_lagrangeSpace (hf : f ∈ M.lagrangeSpace k) :
    ∃ K, ∀ i, LipschitzOnWith K f (M.cell i).closedInterior := by
  refine M.exists_lipschitzOnWith_of_contDiffOn (n := 1) (fun i => ?_) one_ne_zero
  obtain ⟨q, hq, hfq⟩ := (M.mem_lagrangeSpace_iff.mp hf).2 i
  exact (contDiff_of_mem_polynomialsDegLE hq).contDiffOn.congr hfq

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Conformity of the Lagrange space in `W^{1,p}`.** A Lagrange function is the value of an
element of `W^{1,p}` of the open mesh domain, for every `1 ≤ p ≤ ∞`, and its weak gradient is its
classical gradient almost everywhere. Ern–Guermond I, Theorem 18.8; Brenner–Scott (3.3.17). -/
theorem exists_W1p_of_mem_lagrangeSpace (hf : f ∈ M.lagrangeSpace k) :
    ∃ u : W1p volume M.domainOpens p, W1p.value u =ᵐ[volume.restrict M.domainOpens] f ∧
      W1p.gradient u =ᵐ[volume.restrict M.domainOpens] ∇ f := by
  obtain ⟨K, hK⟩ := M.exists_lipschitzOnWith_of_mem_lagrangeSpace hf
  exact M.exists_W1p_of_lipschitzOnWith hK

/-- A Lagrange function is the value of an element of `W^{1,p}(Ω)` for every open subset `Ω` of the
open mesh domain and every `1 ≤ p ≤ ∞`, with its classical gradient as weak gradient. -/
theorem exists_W1p_of_mem_lagrangeSpace_of_le (hΩ : Ω ≤ M.domainOpens)
    (hf : f ∈ M.lagrangeSpace k) :
    ∃ u : W1p volume Ω p, W1p.value u =ᵐ[volume.restrict (Ω : Set _)] f ∧
      W1p.gradient u =ᵐ[volume.restrict (Ω : Set _)] ∇ f := by
  obtain ⟨u, huf, hug⟩ := M.exists_W1p_of_mem_lagrangeSpace (p := p) hf
  exact ⟨W1p.restrictL hΩ u,
    (W1p.value_restrictL_ae hΩ u).trans (ae_restrict_of_ae_restrict_of_subset hΩ huf),
    (W1p.gradient_restrictL_ae hΩ u).trans (ae_restrict_of_ae_restrict_of_subset hΩ hug)⟩

/-- The classical gradient of a Lagrange function lies in `L^q` of the mesh region, for every
exponent `q`. -/
theorem memLp_gradient_of_mem_lagrangeSpace (hf : f ∈ M.lagrangeSpace k) (q : ℝ≥0∞) :
    MemLp (∇ f) q (volume.restrict M.domain) := by
  obtain ⟨u, -, hu⟩ := M.exists_W1p_of_mem_lagrangeSpace (p := ∞) hf
  rw [← M.restrict_domainOpens]
  exact ((Lp.memLp (W1p.gradient u)).ae_eq hu).mono_exponent le_top

/-- The product of a directional derivative of an element of `W^{1,p}` of the open mesh domain and a
Lagrange function is integrable, for every `1 ≤ p ≤ ∞`. -/
theorem integrable_inner_gradient_mul_of_mem_lagrangeSpace (u : W1p volume M.domainOpens p)
    (hf : f ∈ M.lagrangeSpace k) (e : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ⟪W1p.gradient u x, e⟫_ℝ * f x) (volume.restrict M.domainOpens) := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  obtain ⟨r, hr, -⟩ := M.exists_W1p_of_mem_lagrangeSpace (p := p.conjExponent) hf
  exact (W1p.integrable_inner_gradient_mul_value u r e).congr (.mul .rfl hr)

/-- **Conformity of the Lagrange space in `W^{1,p}_0`.** For `1 ≤ p < ∞`, a Lagrange function that
vanishes on the frontier of the mesh region is the value of an element of `W^{1,p}_0` of the open
mesh domain, and its weak gradient is its classical gradient almost everywhere. -/
theorem exists_W1p0_of_mem_lagrangeSpace (hp : p ≠ ∞) (hf : f ∈ M.lagrangeSpace k)
    (h0 : EqOn f 0 (frontier M.domain)) :
    ∃ u : W1p0 volume M.domainOpens p,
      W1p.value (u : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] f ∧
        W1p.gradient (u : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] ∇ f := by
  obtain ⟨K, hK⟩ := M.exists_lipschitzOnWith_of_mem_lagrangeSpace hf
  exact M.exists_W1p0_of_lipschitzOnWith hp hK h0

variable (k Ω p)

/-- The Lagrange finite element functions in `W^{1,p}(Ω)`: the Sobolev functions on `Ω` whose
value is almost everywhere on `Ω` a function of the Lagrange space of degree `k` of the mesh. -/
def lagrangeSubmoduleW1p : Submodule ℝ (W1p volume Ω p) :=
  Ω.submoduleW1pOf p (M.lagrangeSpace k)

/-- The Lagrange finite element functions in `W^{1,p}_0(Ω)`: the elements of `W^{1,p}_0(Ω)`
lying in `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p`. -/
def lagrangeSubmoduleW1p0 : Submodule ℝ (W1p0 volume Ω p) :=
  (M.lagrangeSubmoduleW1p k Ω p).comap (W1p0 volume Ω p).subtype

/-- The zero-boundary Lagrange space is the preimage of the Sobolev subspace represented
by the Lagrange space under the inclusion of `W^{1,p}_0(Ω)` into `W^{1,p}(Ω)`. -/
theorem lagrangeSubmoduleW1p0_def :
    M.lagrangeSubmoduleW1p0 k Ω p =
      (Ω.submoduleW1pOf p (M.lagrangeSpace k)).comap (W1p0 volume Ω p).subtype :=
  (rfl)

variable {k Ω p}

/-- Membership in `lagrangeSubmoduleW1p`: the value is almost everywhere on `Ω` a Lagrange
function. -/
theorem mem_lagrangeSubmoduleW1p_iff {u : W1p volume Ω p} :
    u ∈ M.lagrangeSubmoduleW1p k Ω p ↔
      ∃ v ∈ M.lagrangeSpace k, W1p.value u =ᵐ[volume.restrict (Ω : Set _)] v :=
  Opens.mem_submoduleW1pOf_iff

/-- Constant Sobolev functions belong to the Lagrange space of every degree on the mesh
domain, even though the global representatives must vanish outside the mesh. -/
@[simp]
theorem const_mem_lagrangeSubmoduleW1p (c : ℝ) :
    W1p.const c ∈ M.lagrangeSubmoduleW1p k M.domainOpens p := by
  let q : polynomialsDegLE (Fin d) k := ⟨_, const_mem_polynomialsDegLE (Fin d) k c⟩
  refine M.mem_lagrangeSubmoduleW1p_iff.mpr
    ⟨_, (M.lagrangeOfPolynomial k q).property, (W1p.value_const_ae c).trans ?_⟩
  filter_upwards [ae_restrict_mem M.domainOpens.isOpen.measurableSet] with x hx
  exact (M.eqOn_lagrangeOfPolynomial k q (M.domainOpens_subset_domain hx)).symm

/-- Membership in `lagrangeSubmoduleW1p0`: the underlying element of `W^{1,p}(Ω)` lies in
`lagrangeSubmoduleW1p`. -/
@[simp]
theorem mem_lagrangeSubmoduleW1p0_iff {u : W1p0 volume Ω p} :
    u ∈ M.lagrangeSubmoduleW1p0 k Ω p ↔
      (u : W1p volume Ω p) ∈ M.lagrangeSubmoduleW1p k Ω p :=
  Iff.rfl

/-- An inclusion of Lagrange spaces, possibly of different meshes and degrees, gives an inclusion of
the spaces of Sobolev functions that they represent. -/
theorem lagrangeSubmoduleW1p_le_of_lagrangeSpace_le {M' : SimplicialMesh d} {l : ℕ}
    (h : M.lagrangeSpace k ≤ M'.lagrangeSpace l) :
    M.lagrangeSubmoduleW1p k Ω p ≤ M'.lagrangeSubmoduleW1p l Ω p :=
  Opens.submoduleW1pOf_mono h

/-- An inclusion of Lagrange spaces, possibly of different meshes and degrees, gives an inclusion of
the zero-boundary finite element spaces. -/
theorem lagrangeSubmoduleW1p0_le_of_lagrangeSpace_le {M' : SimplicialMesh d} {l : ℕ}
    (h : M.lagrangeSpace k ≤ M'.lagrangeSpace l) :
    M.lagrangeSubmoduleW1p0 k Ω p ≤ M'.lagrangeSubmoduleW1p0 l Ω p :=
  Submodule.comap_mono (M.lagrangeSubmoduleW1p_le_of_lagrangeSpace_le h)

/-- The Lagrange finite element functions in `W^{1,p}(Ω)` form a finite-dimensional space, for
every open set `Ω`. -/
instance finiteDimensional_lagrangeSubmoduleW1p :
    FiniteDimensional ℝ (M.lagrangeSubmoduleW1p k Ω p) := by
  -- The pairs `(v, u)` of a Lagrange function and a Sobolev function with value `v` on `Ω` form
  -- a space that injects into the Lagrange space, because the value determines a Sobolev
  -- function, and that projects onto `lagrangeSubmoduleW1p`.
  let G : Submodule ℝ (M.lagrangeSpace k × W1p volume Ω p) :=
    { carrier := {x | W1p.value x.2 =ᵐ[volume.restrict (Ω : Set _)] (x.1 : _ → ℝ)}
      zero_mem' := W1p.value_zero_ae
      add_mem' := fun hx hy => W1p.value_add_ae_of_ae_eq hx hy
      smul_mem' := fun c _ hx => W1p.value_smul_ae_of_ae_eq c hx }
  have hinj : Function.Injective ((LinearMap.fst ℝ _ _).comp G.subtype) := fun x y hxy => by
    have h1 : x.val.1 = y.val.1 := by simpa using hxy
    refine Subtype.ext (Prod.ext h1 (W1p.ext_value_ae ?_))
    have hx : W1p.value x.val.2 =ᵐ[volume.restrict (Ω : Set _)] (x.val.1 : _ → ℝ) := x.property
    have hy : W1p.value y.val.2 =ᵐ[volume.restrict (Ω : Set _)] (y.val.1 : _ → ℝ) := y.property
    rw [h1] at hx
    exact hx.trans hy.symm
  have : FiniteDimensional ℝ G := FiniteDimensional.of_injective _ hinj
  refine Submodule.finiteDimensional_of_le (S₂ := G.map (LinearMap.snd ℝ _ _)) ?_
  intro u hu
  obtain ⟨v, hv, huv⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp hu
  exact ⟨(⟨v, hv⟩, u), huv, rfl⟩

/-- The Lagrange finite element functions in `W^{1,p}_0(Ω)` form a finite-dimensional space, for
every open set `Ω`. -/
instance finiteDimensional_lagrangeSubmoduleW1p0 :
    FiniteDimensional ℝ (M.lagrangeSubmoduleW1p0 k Ω p) :=
  FiniteDimensional.of_injective (V₂ := M.lagrangeSubmoduleW1p k Ω p)
    ((W1p0 volume Ω p).subtype.restrict fun _ hu => M.mem_lagrangeSubmoduleW1p0_iff.mp hu)
    -- The restricted map keeps the underlying element of `W^{1,p}(Ω)`.
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext_iff.mp h :))

/-- In dimension at least one, the only Lagrange function of degree `0` in `W^{1,p}_0(Ω)` is zero,
for every `1 ≤ p ≤ ∞`: it takes finitely many values, so its extension by zero has vanishing weak
gradient and is constant, and it vanishes outside the bounded mesh region. -/
@[simp]
theorem lagrangeSubmoduleW1p0_zero [NeZero d] : M.lagrangeSubmoduleW1p0 0 Ω p = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun u hu ↦ ?_
  obtain ⟨v, hv, huv⟩ :=
    M.mem_lagrangeSubmoduleW1p_iff.1 (M.mem_lagrangeSubmoduleW1p0_iff.1 hu)
  obtain ⟨hv0, hvq⟩ := M.mem_lagrangeSpace_iff.1 hv
  -- `v` is a constant `c i` on the cell `i` and zero outside the mesh region.
  choose q hq hvq using hvq
  choose c hc using fun i ↦ (mem_polynomialsDegLE_zero_iff (Fin d)).1 (hq i)
  let U : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p := W1p0.extendByZeroL le_top u
  have hUv : ∀ᵐ x ∂volume, W1p.value U x = (Ω : Set _).indicator v x :=
    (W1p0.value_extendByZeroL_top_ae u).trans
      ((ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).1 huv)
  have hgrad : W1p.gradient U = 0 := by
    have hlevel := ae_all_iff.2 fun i ↦ (W1p.hasWeakFDerivOn U).ae_eq_zero_on_level_set (c i)
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [ae_restrict_of_ae hUv, hlevel,
      (W1p.hasWeakFDerivOn U).ae_eq_zero_on_level_set 0] with x hx hcell hout
    refine innerSL_inj.1 (Eq.trans ?_ (map_zero (innerSL ℝ)).symm)
    by_cases hxM : x ∈ (Ω : Set _) ∩ M.domain
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (M.domain_eq_iUnion ▸ hxM.2)
      exact hcell i (by rw [hx, indicator_of_mem hxM.1, hvq i hi, hc i])
    · refine hout (hx.trans (indicator_apply_eq_zero.2 fun hxΩ ↦ hv0 fun h ↦ hxM ⟨hxΩ, h⟩))
  obtain ⟨t, ht⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (by simpa only [Opens.coe_top] using isPreconnected_univ) hgrad
  -- The constant `t` is zero, because `U` vanishes on the nonempty open complement of the mesh.
  have ht0 : t = 0 := by
    simp only [Opens.coe_top, Measure.restrict_univ] at ht
    obtain ⟨x, hxM, hxt, hxv⟩ := (Measure.dense_of_ae (ht.and hUv)).inter_open_nonempty _
      M.isCompact_domain.isClosed.isOpen_compl (nonempty_compl.2 M.isCompact_domain.ne_univ)
    rw [← hxt, hxv]
    exact indicator_apply_eq_zero.2 fun _ ↦ hv0 hxM
  subst ht0
  have hU : U = 0 :=
    W1p.ext_value ((Lp.eq_zero_iff_ae_eq_zero.2 ht).trans (map_zero W1p.value).symm)
  have hu0 : W1p.restrictL (le_top : Ω ≤ ⊤) U = (u : W1p volume Ω p) :=
    W1p0.restrictL_extendByZeroL le_top u
  ext1
  rw [← hu0, hU, map_zero, ZeroMemClass.coe_zero]

variable (p) in
/-- The Sobolev version of a Lagrange function: an element of `W^{1,p}` of the open mesh domain
whose value is almost everywhere the function; bundled as
`TauCeti.SimplicialMesh.lagrangeEquivW1p`. -/
private def lagrangeW1p (v : M.lagrangeSpace k) : W1p volume M.domainOpens p :=
  (M.exists_W1p_of_mem_lagrangeSpace v.property).choose

private theorem value_lagrangeW1p_ae (v : M.lagrangeSpace k) :
    W1p.value (M.lagrangeW1p p v) =ᵐ[volume.restrict M.domainOpens] v :=
  (M.exists_W1p_of_mem_lagrangeSpace v.property).choose_spec.1

private theorem gradient_lagrangeW1p_ae (v : M.lagrangeSpace k) :
    W1p.gradient (M.lagrangeW1p p v) =ᵐ[volume.restrict M.domainOpens] ∇ (v : _ → ℝ) :=
  (M.exists_W1p_of_mem_lagrangeSpace v.property).choose_spec.2

variable (k p) in
/-- `TauCeti.SimplicialMesh.lagrangeW1p` as a linear map into `lagrangeSubmoduleW1p` of the open
mesh domain. -/
private def lagrangeToW1p :
    M.lagrangeSpace k →ₗ[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens p where
  toFun v := ⟨M.lagrangeW1p p v,
    M.mem_lagrangeSubmoduleW1p_iff.mpr ⟨v, v.property, M.value_lagrangeW1p_ae v⟩⟩
  map_add' v w := Subtype.ext <| W1p.ext_value_ae <| (M.value_lagrangeW1p_ae (v + w)).trans
    (W1p.value_add_ae_of_ae_eq (M.value_lagrangeW1p_ae v) (M.value_lagrangeW1p_ae w)).symm
  map_smul' c v := Subtype.ext <| W1p.ext_value_ae <| (M.value_lagrangeW1p_ae (c • v)).trans
    (W1p.value_smul_ae_of_ae_eq c (M.value_lagrangeW1p_ae v)).symm

/-- The underlying Sobolev function of `TauCeti.SimplicialMesh.lagrangeToW1p` is
`TauCeti.SimplicialMesh.lagrangeW1p`. -/
private theorem coe_lagrangeToW1p (v : M.lagrangeSpace k) :
    (M.lagrangeToW1p k p v : W1p volume M.domainOpens p) = M.lagrangeW1p p v :=
  rfl

private theorem lagrangeToW1p_bijective : Function.Bijective (M.lagrangeToW1p k p) := by
  refine ⟨fun v w h => Subtype.ext (M.eq_of_ae_eq_of_mem_lagrangeSpace (μ := volume) v.property
    w.property ?_),
    fun u => ?_⟩
  · have hvw := congrArg Subtype.val h
    rw [coe_lagrangeToW1p, coe_lagrangeToW1p] at hvw
    have hv := M.value_lagrangeW1p_ae (p := p) v
    rw [hvw] at hv
    exact hv.symm.trans (M.value_lagrangeW1p_ae w)
  · obtain ⟨v, hv, huv⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp u.property
    exact ⟨⟨v, hv⟩,
      Subtype.ext (W1p.ext_value_ae ((M.value_lagrangeW1p_ae ⟨v, hv⟩).trans huv.symm))⟩

variable (k p) in
/-- **The Sobolev version of a Lagrange function**, as a linear equivalence between the Lagrange
space and the Lagrange finite element functions in `W^{1,p}` of the open mesh domain: it sends a
Lagrange function `v` to the unique element of `W^{1,p}` whose value is almost everywhere `v`. -/
def lagrangeEquivW1p : M.lagrangeSpace k ≃ₗ[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens p :=
  LinearEquiv.ofBijective (M.lagrangeToW1p k p) M.lagrangeToW1p_bijective

/-- The value of the Sobolev version of a Lagrange function is the function, almost everywhere on
the open mesh domain. -/
theorem value_lagrangeEquivW1p_ae (v : M.lagrangeSpace k) :
    W1p.value (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p)
      =ᵐ[volume.restrict M.domainOpens] v := by
  rw [lagrangeEquivW1p, LinearEquiv.ofBijective_apply, coe_lagrangeToW1p]
  exact M.value_lagrangeW1p_ae v

/-- The weak gradient of the Sobolev version of a Lagrange function is its classical gradient,
almost everywhere on the open mesh domain. -/
theorem gradient_lagrangeEquivW1p_ae (v : M.lagrangeSpace k) :
    W1p.gradient (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p)
      =ᵐ[volume.restrict M.domainOpens] ∇ (v : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [lagrangeEquivW1p, LinearEquiv.ofBijective_apply, coe_lagrangeToW1p]
  exact M.gradient_lagrangeW1p_ae v

/-- The Sobolev version of a Lagrange function `v` is the element of `W^{1,p}` of the open mesh
domain whose value is almost everywhere `v`. -/
theorem coe_lagrangeEquivW1p_eq_iff (v : M.lagrangeSpace k) (u : W1p volume M.domainOpens p) :
    (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) = u ↔
      W1p.value u =ᵐ[volume.restrict M.domainOpens] v := by
  refine ⟨fun h => h ▸ M.value_lagrangeEquivW1p_ae v, fun h => ?_⟩
  exact W1p.ext_value_ae ((M.value_lagrangeEquivW1p_ae v).trans h.symm)

/-- Lowering the exponent takes the Sobolev version of a Lagrange function to its Sobolev version at
the lower exponent. -/
@[simp]
theorem ofExponentLEL_lagrangeEquivW1p {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (v : M.lagrangeSpace k) :
    W1p.ofExponentLEL hpq (M.lagrangeEquivW1p k q v : W1p volume M.domainOpens q) =
      M.lagrangeEquivW1p k p v := by
  refine ((M.coe_lagrangeEquivW1p_eq_iff v _).2 ?_).symm
  rw [W1p.ofExponentLEL_apply, W1p.coeFn_value_ofExponentLE]
  exact M.value_lagrangeEquivW1p_ae v

/-- The Sobolev version of a Lagrange function does not depend on the degree at which it is
taken. -/
theorem coe_lagrangeEquivW1p_of_le {l : ℕ} (hkl : k ≤ l) (v : M.lagrangeSpace k) :
    (M.lagrangeEquivW1p l p ⟨v, M.lagrangeSpace_mono hkl v.property⟩ :
        W1p volume M.domainOpens p) = M.lagrangeEquivW1p k p v :=
  (M.coe_lagrangeEquivW1p_eq_iff _ _).2 (M.value_lagrangeEquivW1p_ae v)

/-- Restricting a Sobolev function represented by a Lagrange function to an open cell gives
the cell polynomial almost everywhere. -/
theorem value_restrictL_ae_cellPolynomial (v : M.lagrangeSpace k)
    {u : W1p volume M.domainOpens p} (hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] v)
    (i : Fin M.numCells) :
    W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[
      volume.restrict ((M.cell i).cellOpen : Set _)] M.cellPolynomial k i v := by
  refine (W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) u).trans
    (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (M.cellOpen_le_domainOpens i)) hu) ?_)
  exact ((M.eqOn_cellPolynomial k v i).mono (M.cell i).cellOpen_subset_closedInterior).aeEq_restrict
    ((M.cell i).cellOpen).isOpen.measurableSet

/-- The Sobolev version of a polynomial on the mesh region is almost everywhere that polynomial on
every open cell. -/
theorem value_restrictL_lagrangeOfPolynomial_ae (q : polynomialsDegLE (Fin d) k)
    (i : Fin M.numCells) :
    W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
      (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k q) : W1p volume M.domainOpens p)) =ᵐ[
        volume.restrict ((M.cell i).cellOpen : Set _)] q := by
  simpa only [cellPolynomial_lagrangeOfPolynomial] using
    M.value_restrictL_ae_cellPolynomial _
      (M.value_lagrangeEquivW1p_ae (p := p) (M.lagrangeOfPolynomial k q)) i

/-- The classical gradient of a Lagrange function is, almost everywhere on each closed cell, the
gradient of the cell polynomial. -/
theorem gradient_coe_ae_eq_gradient_cellPolynomial (v : M.lagrangeSpace k) (i : Fin M.numCells) :
    ∇ (v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (M.cell i).closedInterior]
      ∇ (M.cellPolynomial k i v : EuclideanSpace ℝ (Fin d) → ℝ) := by
  filter_upwards [(M.cell i).convex_closedInterior.ae_restrict_mem_interior volume] with x hx
  exact ((M.eqOn_cellPolynomial k v i).eventuallyEq_of_mem
    (mem_interior_iff_mem_nhds.mp hx)).gradient_eq

/-- The weak gradient of a Sobolev function represented by a Lagrange function is, almost
everywhere on each closed cell, the classical gradient of the cell polynomial. -/
theorem gradient_ae_eq_gradient_cellPolynomial (v : M.lagrangeSpace k)
    {u : W1p volume M.domainOpens p} (hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] v)
    (i : Fin M.numCells) :
    W1p.gradient u =ᵐ[volume.restrict (M.cell i).closedInterior]
      ∇ (M.cellPolynomial k i v : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hg := M.gradient_lagrangeEquivW1p_ae (p := p) v
  rw [(M.coe_lagrangeEquivW1p_eq_iff v u).2 hu] at hg
  exact Filter.EventuallyEq.trans (M.ae_restrict_domainOpens_iff.1 hg i)
    (M.gradient_coe_ae_eq_gradient_cellPolynomial v i)

/-- The Sobolev version of a Lagrange function restricts to zero on an open cell if and only if
the function vanishes on the closed cell. -/
@[simp]
theorem restrictL_lagrangeEquivW1p_eq_zero_iff {v : M.lagrangeSpace k} {i : Fin M.numCells} :
    W1p.restrictL (M.cellOpen_le_domainOpens i)
        (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) = 0 ↔
      EqOn v.val 0 (M.cell i).closedInterior := by
  have hv := M.value_restrictL_ae_cellPolynomial v (M.value_lagrangeEquivW1p_ae (p := p) v) i
  refine ⟨fun h ↦ ?_, fun h ↦ W1p.ext_value_ae (hv.trans (Filter.EventuallyEq.trans ?_
    W1p.value_zero_ae.symm))⟩
  · rw [h] at hv
    have hq := eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen (mu := volume)
      (M.cellPolynomial k i v).property (zero_mem (polynomialsDegLE (Fin d) k))
      (M.cell i).cellOpen.isOpen
      ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))
      (hv.symm.trans W1p.value_zero_ae)
    exact (M.eqOn_cellPolynomial k v i).trans fun x _ ↦ congrFun hq x
  · have hq := (M.cellPolynomial_eq_iff k v i 0).2 h
    rw [hq, Submodule.coe_zero]

/-- On each closed cell of a mesh, the value and weak gradient of a Sobolev Lagrange function
on the open mesh domain agree almost everywhere with a polynomial of degree at most `k` and its
classical gradient, respectively, for `1 ≤ p ≤ ∞`. -/
theorem exists_cellPolynomial_ae_eq_value_gradient
    {u : W1p volume M.domainOpens p} (hu : u ∈ M.lagrangeSubmoduleW1p k M.domainOpens p)
    (i : Fin M.numCells) :
    ∃ q ∈ polynomialsDegLE (Fin d) k,
      W1p.value u =ᵐ[volume.restrict (M.cell i).closedInterior] q ∧
        W1p.gradient u =ᵐ[volume.restrict (M.cell i).closedInterior] ∇ q := by
  obtain ⟨v, hv, huv⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp hu
  have huv' : W1p.value u =ᵐ[volume.restrict (M.cell i).closedInterior] v :=
    M.ae_restrict_domainOpens_iff.1 huv i
  exact ⟨M.cellPolynomial k i ⟨v, hv⟩, (M.cellPolynomial k i ⟨v, hv⟩).property,
    huv'.trans ((M.eqOn_cellPolynomial k ⟨v, hv⟩ i).aeEq_restrict
      (M.cell i).isClosed_closedInterior.measurableSet),
    M.gradient_ae_eq_gradient_cellPolynomial ⟨v, hv⟩ huv i⟩

/-- **Piecewise affine functions have piecewise constant gradient.** If a Lagrange function `Q` of
degree one represents `u ∈ W^{1,p}` of the open mesh domain, then on every closed cell the weak
gradient of `u` is almost everywhere a constant `g`, which gives the increments of `Q`. -/
theorem exists_gradient_ae_eq_const_of_mem_lagrangeSpace_one
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : Q ∈ M.lagrangeSpace 1)
    {u : W1p volume M.domainOpens p} (hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] Q)
    (i : Fin M.numCells) :
    ∃ g : EuclideanSpace ℝ (Fin d),
      (∀ᵐ x ∂volume.restrict (M.cell i).closedInterior, W1p.gradient u x = g) ∧
        ∀ x ∈ (M.cell i).closedInterior, ∀ y ∈ (M.cell i).closedInterior,
          Q x - Q y = ⟪g, x - y⟫_ℝ := by
  have hQr : EqOn Q (M.cellPolynomial 1 i ⟨Q, hQ⟩ : EuclideanSpace ℝ (Fin d) → ℝ)
      (M.cell i).closedInterior := M.eqOn_cellPolynomial 1 ⟨Q, hQ⟩ i
  have hgr := M.gradient_ae_eq_gradient_cellPolynomial ⟨Q, hQ⟩ hu i
  obtain ⟨A, hA⟩ := mem_polynomialsDegLE_one_iff.1 (M.cellPolynomial 1 i ⟨Q, hQ⟩).property
  rw [← hA] at hQr hgr
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    A.linear.toContinuousLinearMap, hgr.mono fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h : HasFDerivAt A A.linear.toContinuousLinearMap x :=
      ContinuousAffineMap.hasFDerivAt ⟨A, A.continuous_of_finiteDimensional⟩
    rw [hx, gradient, h.fderiv]
  · rw [hQr hx, hQr hy, InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap',
      ← vsub_eq_sub, ← AffineMap.linear_apply_vsub, vsub_eq_sub]

/-- **Derivatives of functions with zero cell means are orthogonal to `P₁`.** If `w ∈ W^{1,p}_0` of
the open mesh domain has integral zero over every cell and `f` is a continuous piecewise affine
function, then `∫ ⟪∇w, e⟫ f = 0` for every direction `e`: after an integration by parts, `w` is
integrated against `⟪∇f, e⟫`, which is constant on every cell. -/
theorem setIntegral_inner_gradient_mul_eq_zero
    {w : W1p0 volume M.domainOpens p}
    (h0 : ∀ i, ∫ x in (M.cell i).closedInterior,
      W1p.value (w : W1p volume M.domainOpens p) x = 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ M.lagrangeSpace 1)
    (e : EuclideanSpace ℝ (Fin d)) :
    ∫ x in M.domainOpens, ⟪W1p.gradient (w : W1p volume M.domainOpens p) x, e⟫_ℝ * f x = 0 := by
  obtain rfl | hd := eq_or_ne d 0
  · simp [Subsingleton.elim e 0]
  have : NeZero d := ⟨hd⟩
  obtain ⟨w, hw⟩ := w
  -- Represent `f` in `W^{1,q}` for the conjugate exponent `q`.
  let q := p.conjExponent
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  obtain ⟨r, hrf, -⟩ := M.exists_W1p_of_mem_lagrangeSpace (p := q) hf
  have hr : r ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens q :=
    M.mem_lagrangeSubmoduleW1p_iff.2 ⟨f, hf, hrf⟩
  have hparts := W1p.setIntegral_inner_gradient_mul_value_eq_neg r hw e
  have hint := W1p.integrable_inner_gradient_mul_value r w e
  -- On each cell `⟪∇r, e⟫` is constant, so the integral over the cell vanishes.
  have hcell (i) : ∫ x in (M.cell i).closedInterior,
      ⟪W1p.gradient r x, e⟫_ℝ * W1p.value w x = 0 := by
    obtain ⟨s, hs, -, hgrad⟩ := M.exists_cellPolynomial_ae_eq_value_gradient hr i
    obtain ⟨c, hc⟩ := (mem_polynomialsDegLE_zero_iff (Fin d)).1
      (fderiv_apply_mem_polynomialsDegLE hs e)
    have hcongr : (fun x ↦ ⟪W1p.gradient r x, e⟫_ℝ * W1p.value w x)
        =ᵐ[volume.restrict (M.cell i).closedInterior] fun x ↦ c * W1p.value w x := by
      filter_upwards [hgrad] with x hx
      rw [hx, inner_gradient_left, show fderiv ℝ s x e = c from congrFun hc x]
    rw [integral_congr_ae hcongr, integral_const_mul, h0 i, mul_zero]
  have hzero : ∫ x in M.domainOpens, ⟪W1p.gradient r x, e⟫_ℝ * W1p.value w x = 0 := by
    rw [M.setIntegral_domainOpens_eq_sum hint, Finset.sum_eq_zero fun i _ ↦ hcell i]
  rw [hzero, zero_eq_neg] at hparts
  rw [← hparts]
  refine integral_congr_ae ?_
  filter_upwards [hrf] with x hx
  rw [hx, mul_comm]

/-- **Equal cell means give equal derivatives against `P₁`.** If `u, v ∈ W^{1,p}_0` of the open mesh
domain have the same integral over every cell, then `∫ ⟪∇v, e⟫ f = ∫ ⟪∇u, e⟫ f` for every direction
`e` and every continuous piecewise affine function `f`. -/
theorem setIntegral_inner_gradient_mul_eq_of_setIntegral_eq
    {u v : W1p0 volume M.domainOpens p}
    (huv : ∀ i, ∫ x in (M.cell i).closedInterior, W1p.value (v : W1p volume M.domainOpens p) x =
      ∫ x in (M.cell i).closedInterior, W1p.value (u : W1p volume M.domainOpens p) x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ M.lagrangeSpace 1)
    (e : EuclideanSpace ℝ (Fin d)) :
    ∫ x in M.domainOpens, ⟪W1p.gradient (v : W1p volume M.domainOpens p) x, e⟫_ℝ * f x =
      ∫ x in M.domainOpens, ⟪W1p.gradient (u : W1p volume M.domainOpens p) x, e⟫_ℝ * f x := by
  have h := M.setIntegral_inner_gradient_mul_eq_zero (w := v - u) (fun i ↦ by
    rw [Submodule.coe_sub,
      integral_congr_ae (ae_mono (M.restrict_closedInterior_le i) (W1p.value_sub_ae _ _))]
    simp only [Pi.sub_apply]
    rw [integral_sub (M.integrableOn_value_closedInterior _ i)
      (M.integrableOn_value_closedInterior _ i), huv i, sub_self]) hf e
  have hint (g : W1p volume M.domainOpens p) :=
    M.integrable_inner_gradient_mul_of_mem_lagrangeSpace g hf e
  rw [← sub_eq_zero, ← integral_sub (hint v) (hint u), ← h]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_sub_ae (v : W1p volume M.domainOpens p) u] with x hx
  rw [Submodule.coe_sub, hx, Pi.sub_apply, inner_sub_left, sub_mul]

/-- For `p < ∞`, the Sobolev version of a Lagrange function vanishing on the frontier of the mesh
region lies in `W^{1,p}_0` of the open mesh domain. -/
theorem coe_lagrangeEquivW1p_mem_w1p0Submodule (hp : p ≠ ∞) (v : M.lagrangeSpace k)
    (h0 : EqOn (v : EuclideanSpace ℝ (Fin d) → ℝ) 0 (frontier M.domain)) :
    (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) ∈
      w1p0Submodule volume M.domainOpens p := by
  obtain ⟨u, hu, -⟩ := M.exists_W1p0_of_mem_lagrangeSpace hp v.property h0
  rw [(M.coe_lagrangeEquivW1p_eq_iff v _).2 hu]
  exact u.property

/-- At positive degree the dimension of the Lagrange finite element functions in `W^{1,p}` of the
open mesh domain is the number of distinct global nodes. -/
theorem finrank_lagrangeSubmoduleW1p (hk : 0 < k) :
    Module.finrank ℝ (M.lagrangeSubmoduleW1p k M.domainOpens p) = Nat.card (M.globalNodes k) :=
  (M.lagrangeEquivW1p k p).finrank_eq.symm.trans (M.finrank_lagrangeSpace k hk)

/-- On a single simplex, the space of mean-zero affine functions has dimension `d`. -/
theorem finrank_ker_integralL_lagrangeSubmoduleW1p_one_of_numCells_eq_one (hM : M.numCells = 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Module.finrank ℝ (LinearMap.ker (W1p.integralL.toLinearMap.domRestrict
      (M.lagrangeSubmoduleW1p 1 M.domainOpens p))) = d := by
  let : Unique (Fin M.numCells) := by rw [hM]; infer_instance
  let i : Fin M.numCells := default
  have hnodes : M.globalNodes 1 = range (M.cell i).points := by
    rw [← (M.cell i).range_node_one]
    calc
      M.globalNodes 1 = ⋃ j, range ((M.cell j).node 1) := by
        ext x
        rw [mem_iUnion]
        exact M.mem_globalNodes 1
      _ = _ := iSup_unique (fun j ↦ range ((M.cell j).node 1))
  have hdim : Module.finrank ℝ (M.lagrangeSubmoduleW1p 1 M.domainOpens p) = d + 1 := by
    rw [M.finrank_lagrangeSubmoduleW1p one_pos, hnodes,
      Nat.card_range_of_injective (M.cell i).independent.injective, Nat.card_fin]
  let L : Module.Dual ℝ (M.lagrangeSubmoduleW1p 1 M.domainOpens p) :=
    W1p.integralL.toLinearMap.domRestrict _
  have hu : (W1p.const 1 : W1p volume M.domainOpens p) ∈
      M.lagrangeSubmoduleW1p 1 M.domainOpens p := by
    let c : polynomialsDegLE (Fin d) 1 := ⟨_, const_mem_polynomialsDegLE _ 1 1⟩
    refine M.mem_lagrangeSubmoduleW1p_iff.mpr ⟨_, (M.lagrangeOfPolynomial 1 c).property,
      (W1p.value_const_ae _).trans ?_⟩
    exact ((M.eqOn_lagrangeOfPolynomial 1 c).mono M.domainOpens_subset_domain).symm.aeEq_restrict
      M.domainOpens.isOpen.measurableSet
  have hL : L ≠ 0 := by
    intro h
    unfold L at h
    have hz := LinearMap.congr_fun h ⟨_, hu⟩
    have hne : (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
      ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i)).mono (M.cellOpen_le_domainOpens i)
    have hpos := M.domainOpens.isOpen.measure_pos volume hne
    simp only [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, W1p.integralL_const,
      mul_one, LinearMap.zero_apply] at hz
    exact (ENNReal.toReal_pos hpos.ne' (isFiniteMeasure_restrict.mp inferInstance)).ne' hz
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero
    (V₁ := M.lagrangeSubmoduleW1p 1 M.domainOpens p) (f := L) hL
  rw [hdim] at hker
  exact Nat.add_right_cancel hker

/-- Assemble continuous nodal functionals on an input space into a Lagrange projection.
If each functional evaluates discrete inputs presented by `f` at its node, the projection
recovers every such input as a discrete Sobolev function. -/
theorem exists_lagrangeProjection_of_nodalFunctionals {E : Type*} [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace E] (hk : 0 < k) (f : W1p volume M.domainOpens p → E)
    (L : M.globalNodes k → StrongDual ℝ E)
    (hL : ∀ a (v : M.lagrangeSpace k), L a (f (M.lagrangeEquivW1p k p v).val) = v.val a) :
    ∃ I : E →L[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens p,
      (∀ u (a : M.globalNodes k), ((M.lagrangeEquivW1p k p).symm (I u)).val a = L a u) ∧
      ∀ v : M.lagrangeSubmoduleW1p k M.domainOpens p, I (f v) = v := by
  classical
  let _ := Fintype.ofFinite (M.globalNodes k)
  let R := (M.lagrangeNodesEquiv k hk).symm.trans (M.lagrangeEquivW1p k p)
  let I := (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := M.globalNodes k → ℝ)
    (F' := M.lagrangeSubmoduleW1p k M.domainOpens p) R.toLinearMap).comp
    (ContinuousLinearMap.pi L)
  have hI (u : E) (a : M.globalNodes k) :
      ((M.lagrangeEquivW1p k p).symm (I u)).val a = L a u := by simp [I, R]
  refine ⟨I, hI, fun v ↦ ?_⟩
  apply (M.lagrangeEquivW1p k p).symm.injective
  apply (M.lagrangeNodesEquiv k hk).injective
  ext a
  rw [lagrangeNodesEquiv_apply, hI, lagrangeNodesEquiv_apply]
  simpa only [LinearEquiv.apply_symm_apply] using hL a ((M.lagrangeEquivW1p k p).symm v)

end SimplicialMesh

end TauCeti
