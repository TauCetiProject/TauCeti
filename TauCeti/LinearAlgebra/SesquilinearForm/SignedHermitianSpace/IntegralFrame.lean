/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Hyperbolic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Lattice.Bezout
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic.Family

/-!
# Integral hyperbolic frames

Let `R` be a commutative ring whose finitely generated ideals are principal, `E` its total ring of
fractions, and `σ` an involution of `E` preserving `R`. The hyperbolic space `H^ι` over `E`, that
is `E^ι × E^ι` with the `ε`-hermitian form `h ((a, b), (c, d)) = ∑ σ (aᵢ) dᵢ + ε σ (bᵢ) cᵢ`, has
the self-dual lattice `R^ι × R^ι`, the hyperbolic space over `R`. This file proves that the
isometries of this lattice act transitively on the maximal isotropic subspaces of `H^ι` which are
the span of the first half of a hyperbolic frame.

Group-theoretically this is the Iwasawa decomposition `U(H^ι) = P · K` for the stabilizer `P` of a
maximal isotropic subspace and the stabilizer `K` of the lattice. It holds for every sign `ε` and
without any assumption on `2`, because the form on `R^ι × R^ι` is even: `h(z, z)` has the form
`d + ε σ(d)` with `d ∈ R` for every `z` in the lattice. Neither `R` nor `E` is assumed to be a
domain, so that `E` may be a split quadratic algebra `F × F`.

## Main results

* `TauCeti.SignedHermitianSpace.exists_isHyperbolicFrame_hyperbolic`: over a commutative ring, an
  isotropic family of the hyperbolic space `H^ι` which has a dual family is the first half of a
  hyperbolic frame.
* `TauCeti.SignedHermitianSpace.IsHyperbolicFrame.exists_isometryEquiv_hyperbolic_map_range_inl_eq`:
  for a hyperbolic frame `x`, `y` of `H^ι` over `E`, some isometry of the lattice `R^ι × R^ι`
  carries the first coordinate subspace `E^ι × 0` onto the span of `x`.

## References

* [J. Tits, *Reductive groups over local fields*], §3.3.2, for the Iwasawa decomposition.
* O. T. O'Meara, *Introduction to Quadratic Forms*, §82, for lattices and their duals.
-/

public section

open Module

namespace TauCeti.SignedHermitianSpace

section CommRing

variable {K : Type*} [CommRing K] {σ : K →+* K} [RingHomInvPair σ σ] {ε : ℤˣ}
  {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]

/-- **Hyperbolic frames from isotropic families.** Over a commutative ring, a finite family `x`
spanning a totally isotropic submodule of the hyperbolic space `H^ι` and admitting a dual family
`u`, `h (x i) (u j) = δᵢⱼ`, is the first half of a hyperbolic frame. The dual family can be made
isotropic because the form of `H^ι` is even. -/
theorem exists_isHyperbolicFrame_hyperbolic {x u : κ → (ι → K) × (ι → K)}
    (hxx : ∀ i j, (hyperbolic K σ ε ι).form (x i) (x j) = 0)
    (hxu : ∀ i j, (hyperbolic K σ ε ι).form (x i) (u j) = if i = j then 1 else 0) :
    ∃ y, (hyperbolic K σ ε ι).IsHyperbolicFrame x y := by
  have hε : ((ε : ℤ) : K) * ((ε : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  obtain ⟨y, hyx, hyy, -⟩ := (hyperbolic K σ ε ι).form.exists_dual_isotropic_family
    (ε := ((ε : ℤ) : K))
    (fun v w ↦ by rw [(hyperbolic K σ ε ι).form_swap w v, Int.units_smul_eq_cast_mul])
    x (fun j ↦ ((ε : ℤ) : K) • u j)
    (fun i ↦ ⟨∑ k, σ ((((ε : ℤ) : K) • u i).1 k) * (((ε : ℤ) : K) • u i).2 k, by
      rw [hyperbolic_form_apply, Finset.sum_add_distrib, map_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_mul, RingHomInvPair.comp_apply_eq₂, Int.units_smul_eq_cast_mul,
          mul_comm (σ _)]⟩)
    hxx (fun i j ↦ by
      simp only [map_smulₛₗ, LinearMap.smul_apply, map_intCast, smul_eq_mul,
        form_right_left_of_form_left_right hxu]
      split_ifs <;> simp [hε])
  refine ⟨fun j ↦ ((ε : ℤ) : K) • y j, hxx, by simp [hyy], fun i j ↦ ?_⟩
  rw [map_smul, (hyperbolic K σ ε ι).form_swap (y j), hyx, Int.units_smul_eq_cast_mul]
  split_ifs <;> simp_all

end CommRing

section Integral

variable {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
  {τ : R →+* R} {σ : E →+* E} [RingHomInvPair τ τ] [RingHomInvPair σ σ] {ε : ℤˣ}
  {ι : Type*} [Fintype ι]

variable (R E ι) in
/-- The inclusion of the lattice `R^ι × R^ι` in `E^ι × E^ι`. -/
private def incl : (ι → R) × (ι → R) →ₗ[R] (ι → E) × (ι → E) :=
  ((Algebra.linearMap R E).compLeft ι).prodMap ((Algebra.linearMap R E).compLeft ι)

omit [Fintype ι] in
private theorem incl_apply (u : (ι → R) × (ι → R)) :
    incl R E ι u = (algebraMap R E ∘ u.1, algebraMap R E ∘ u.2) :=
  rfl

/-- The inclusion of the lattice is isometric. -/
private theorem form_incl (hτ : ∀ r, algebraMap R E (τ r) = σ (algebraMap R E r))
    (u v : (ι → R) × (ι → R)) :
    (hyperbolic E σ ε ι).form (incl R E ι u) (incl R E ι v) =
      algebraMap R E ((hyperbolic R τ ε ι).form u v) := by
  simp [incl_apply, hτ, Int.units_smul_eq_cast_mul]

omit [RingHomInvPair τ τ] in
/-- The lattice is self-dual: a vector pairing integrally with the lattice lies in the lattice. -/
private theorem exists_incl_eq
    (hτ : ∀ r, algebraMap R E (τ r) = σ (algebraMap R E r)) {z : (ι → E) × (ι → E)}
    (hz : ∀ u, (hyperbolic E σ ε ι).form z (incl R E ι u) ∈ (1 : Submodule R E)) :
    ∃ r, incl R E ι r = z := by
  classical
  have hσ {a : E} (ha : σ a ∈ (1 : Submodule R E)) : ∃ r, algebraMap R E r = a := by
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 ha
    exact ⟨τ r, by rw [hτ, hr, RingHomInvPair.comp_apply_eq₂]⟩
  have h₁ (i : ι) : ∃ r, algebraMap R E r = z.1 i := hσ <| by
    simpa [incl_apply, Pi.single_apply, apply_ite (algebraMap R E)] using hz (0, Pi.single i 1)
  have h₂ (i : ι) : ∃ r, algebraMap R E r = z.2 i := hσ <| by
    have h : ε • σ (z.2 i) ∈ (1 : Submodule R E) := by
      simpa [incl_apply, Pi.single_apply, apply_ite (algebraMap R E), -Submodule.mem_one]
        using hz (Pi.single i 1, 0)
    have h' : ε • ε • σ (z.2 i) ∈ (1 : Submodule R E) := zsmul_mem h (ε : ℤ)
    rwa [smul_smul, Int.units_mul_self, one_smul] at h'
  choose r₁ hr₁ using h₁
  choose r₂ hr₂ using h₂
  exact ⟨(r₁, r₂), Prod.ext (funext hr₁) (funext hr₂)⟩

variable [IsBezout R] [IsFractionRing R E]

/-- The pairings of the vectors of the lattice with a family `x` of `E^ι × E^ι` admitting a dual
family form a full lattice in `E^ι`, which is the span of a basis of `E^ι`. -/
private theorem exists_basis_range_eq_span [DecidableEq ι] {x y : ι → (ι → E) × (ι → E)}
    (hxy : ∀ i j, (hyperbolic E σ ε ι).form (x i) (y j) = if i = j then 1 else 0) :
    ∃ e : Basis ι E (ι → E),
      LinearMap.range (((LinearMap.pi fun i ↦ (hyperbolic E σ ε ι).form (x i) :
        (ι → E) × (ι → E) →ₗ[E] ι → E).restrictScalars R) ∘ₗ incl R E ι) =
        Submodule.span R (Set.range e) := by
  let q : (ι → E) × (ι → E) →ₗ[E] ι → E := LinearMap.pi fun i ↦ (hyperbolic E σ ε ι).form (x i)
  let b := (Pi.basisFun R ι).prod (Pi.basisFun R ι)
  have hq : LinearMap.range (q.restrictScalars R ∘ₗ incl R E ι) =
      Submodule.span R (Set.range (q ∘ incl R E ι ∘ b)) := by
    rw [← Submodule.map_top, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  have hb : incl R E ι ∘ b = (Pi.basisFun E ι).prod (Pi.basisFun E ι) := by
    funext s
    rw [Function.comp_apply, incl_apply]
    obtain s | s := s <;> refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      simp [b, Pi.single_apply, apply_ite (algebraMap R E)]
  have : (LinearMap.range (q.restrictScalars R ∘ₗ incl R E ι)).IsFullLattice E := by
    rw [hq]
    refine Submodule.isFullLattice_span (Set.finite_range _) ?_
    rw [hb, Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top]
    exact fun w ↦ ⟨∑ j, w j • y j, funext fun i ↦ by simp [q, hxy, -hyperbolic_form_apply]⟩
  have := Submodule.IsFullLattice.free_of_isBezout E
    (LinearMap.range (q.restrictScalars R ∘ₗ incl R E ι))
  exact Submodule.exists_basis_eq_span _ (Pi.basisFun E ι)

/-- Any family `x` of `E^ι × E^ι` with a dual family spans the same submodule as a family `x'` of
vectors of the lattice `R^ι × R^ι` with a dual family in the lattice. -/
private theorem exists_integral_dual_family [DecidableEq ι]
    (hτ : ∀ r, algebraMap R E (τ r) = σ (algebraMap R E r)) {x y : ι → (ι → E) × (ι → E)}
    (hxy : ∀ i j, (hyperbolic E σ ε ι).form (x i) (y j) = if i = j then 1 else 0) :
    ∃ x' u : ι → (ι → R) × (ι → R),
      (∀ i j, (hyperbolic R τ ε ι).form (x' i) (u j) = if i = j then 1 else 0) ∧
      Submodule.span E (Set.range (incl R E ι ∘ x')) = Submodule.span E (Set.range x) := by
  let q : (ι → E) × (ι → E) →ₗ[E] ι → E := LinearMap.pi fun i ↦ (hyperbolic E σ ε ι).form (x i)
  obtain ⟨e, he⟩ := exists_basis_range_eq_span (R := R) hxy
  -- replace `x` by the family `z` whose pairings are the coordinates in the basis `e`
  let z (j : ι) : (ι → E) × (ι → E) := ∑ i, σ (e.repr (Pi.single i 1) j) • x i
  have hz (j : ι) (v : (ι → E) × (ι → E)) :
      (hyperbolic E σ ε ι).form (z j) v = e.repr (q v) j := by
    rw [show q v = ∑ i, q v i • Pi.single i (1 : E) by simpa using pi_eq_sum_univ' (q v)]
    simp [z, q, mul_comm, -hyperbolic_form_apply]
  -- its members pair integrally with the self-dual lattice, hence lie in it
  choose r hr using fun j ↦ exists_incl_eq hτ (z := z j) fun u ↦ by
    rw [hz]
    exact Submodule.mem_one.2 <| (e.mem_span_range_iff_forall_repr_mem _).1 (he ▸ ⟨u, rfl⟩) j
  -- and the basis `e` consists of pairings with vectors of the lattice, the dual family
  have hu (j : ι) : ∃ u, q (incl R E ι u) = e j :=
    (he ▸ Submodule.subset_span ⟨j, rfl⟩ :
      e j ∈ LinearMap.range (q.restrictScalars R ∘ₗ incl R E ι))
  choose u hu using hu
  refine ⟨r, u, fun i j ↦ IsFractionRing.injective R E ?_, ?_⟩
  · rw [← form_incl hτ, hr, hz, hu, Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp_all
  rw [show incl R E ι ∘ r = z from funext hr]
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun j ↦ ?_))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_))
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · -- `x i` is the combination of the `z j` with coefficients the coordinates of the `e j`
    have hcoef (k : ι) :
        ∑ j, σ (e j i) * σ (e.repr (Pi.single k 1) j) = if k = i then 1 else 0 := by
      have := congrArg σ (congrFun (e.sum_repr (Pi.single k 1)) i)
      simpa [Pi.single_apply, mul_comm, apply_ite σ, eq_comm] using this
    have h : x i = ∑ j, σ (e j i) • z j := by
      simp only [z, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp [← Finset.sum_smul, hcoef]
    rw [SetLike.mem_coe, h]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Transitivity of the isometries of the hyperbolic lattice.** Let `R` be a commutative ring
whose finitely generated ideals are principal, `E` its total ring of fractions and `σ` an involution
of `E` restricting to an involution `τ` of `R`. For every hyperbolic frame `x`, `y` of the
hyperbolic space `E^ι × E^ι`, there is an isometry `f` of the lattice `R^ι × R^ι` whose
extension `g` to `E^ι × E^ι` carries `E^ι × 0` onto the span of `x`. -/
theorem IsHyperbolicFrame.exists_isometryEquiv_hyperbolic_map_range_inl_eq [DecidableEq ι]
    (hτ : ∀ r, algebraMap R E (τ r) = σ (algebraMap R E r)) {x y : ι → (ι → E) × (ι → E)}
    (hxy : (hyperbolic E σ ε ι).IsHyperbolicFrame x y) :
    ∃ (f : IsometryEquiv (hyperbolic R τ ε ι) (hyperbolic R τ ε ι))
      (g : IsometryEquiv (hyperbolic E σ ε ι) (hyperbolic E σ ε ι)),
      (∀ u, g (algebraMap R E ∘ u.1, algebraMap R E ∘ u.2) =
        (algebraMap R E ∘ (f u).1, algebraMap R E ∘ (f u).2)) ∧
      (LinearMap.range (LinearMap.inl E (ι → E) (ι → E))).map g.toLinearEquiv.toLinearMap =
        Submodule.span E (Set.range x) := by
  obtain ⟨x', u, hx'u, hspan⟩ := exists_integral_dual_family hτ hxy.form_left_right
  -- the integral family `x'` lies in the isotropic span of `x`
  have hxx (i j : ι) : (hyperbolic R τ ε ι).form (x' i) (x' j) = 0 := by
    have hle : Submodule.span E (Set.range x) ≤
        (Submodule.span E (Set.range x)).orthogonalBilin (hyperbolic E σ ε ι).form := by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun j ↦ ?_)
      rw [SetLike.mem_coe, Submodule.mem_orthogonalBilin_span]
      rintro _ ⟨i, rfl⟩
      exact hxy.form_left i j
    have hmem (i : ι) : incl R E ι (x' i) ∈ Submodule.span E (Set.range x) :=
      hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    refine IsFractionRing.injective R E ?_
    rw [← form_incl hτ, map_zero]
    exact Submodule.mem_orthogonalBilin.1 (hle (hmem j)) _ (hmem i)
  obtain ⟨y', hy'⟩ := exists_isHyperbolicFrame_hyperbolic hxx hx'u
  have hE : (hyperbolic E σ ε ι).IsHyperbolicFrame (incl R E ι ∘ x') (incl R E ι ∘ y') :=
    { form_left i j := by simp only [Function.comp_apply, form_incl hτ, hy'.form_left, map_zero]
      form_right i j := by simp only [Function.comp_apply, form_incl hτ, hy'.form_right, map_zero]
      form_left_right i j := by
        simp only [Function.comp_apply, form_incl hτ, hy'.form_left_right]
        split_ifs <;> simp }
  refine ⟨.ofSurjective _ hy'.form_hyperbolicFrameMap
    (hy'.surjective_hyperbolicFrameMap (LinearEquiv.refl _ _).surjective), .ofSurjective _
    hE.form_hyperbolicFrameMap (hE.surjective_hyperbolicFrameMap (LinearEquiv.refl _ _).surjective),
    fun u ↦ ?_, ?_⟩
  · simp only [IsometryEquiv.coe_ofSurjective, ← incl_apply]
    simp only [hyperbolicFrameMap_apply, map_add, map_sum, map_smul, incl_apply u,
      Function.comp_apply, algebraMap_smul]
  · rw [← hspan, ← map_range_inl_hyperbolicFrameMap E _ (incl R E ι ∘ y')]
    exact congrArg (Submodule.map · _) <| LinearMap.ext <| congrFun <|
      IsometryEquiv.coe_ofSurjective _ hE.form_hyperbolicFrameMap _

end Integral

end TauCeti.SignedHermitianSpace
