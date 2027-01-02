/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.PiDegree
public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.AlgebraicTopology.LocalCoefficient

/-!
# Complexes with coefficients in a local system from weighted path classes

Let `L` be a local system on a space `X`, `P` a finite set of generators sitting at points `pt x`
of `X`, with an index `ind : P → ℤ`. Suppose that for each pair `(x, y)` there is a type `Q x y` of
connecting objects, each with a homotopy class of paths `cl x y q` from `pt x` to `pt y`, and
finitely supported weights `ε x y : Q x y →₀ R`. The complex with coefficients in `L` has as
chains the families `c` with `c x ∈ L(pt x)`, and as boundary

  `(∂ c)(y) = Σ_x Σ_q ε(q) · L(cl q)(c x)`,

where `x` runs over the generators with `ind x = ind y + 1`. This is the shape of the Morse and
Floer complexes with local coefficients, with the trajectories, modulo translation, as connecting
objects (Hatcher §3.H; Barraud–Damian–Humilière–Oancea §1.4).

* **The boundary** (`TauCeti.LocalCoefficientSystem.twistedBoundary`) lowers the index by one
  (`TauCeti.LocalCoefficientSystem.isHomogeneous_twistedBoundary`). With constant coefficients its
  components are the multiplications by the weighted counts
  (`TauCeti.LocalCoefficientSystem.twistedBoundaryMap_constantFunctor`).
* **The complex.** Whether the boundary squares to zero depends on the data, and is a hypothesis
  of the complex `TauCeti.LocalCoefficientSystem.twistedComplex`. It is written in the
  cohomological grading, a generator `x` sitting in degree `-ind x`, and it is functorial in `L`
  (`TauCeti.LocalCoefficientSystem.twistedComplexMap`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

open CategoryTheory

universe u v w uP uQ

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] {X : TopCat.{v}} {P : Type uP} {pt : P → X}
  {Q : P → P → Type uQ} (L K : LocalCoefficientSystem.{u, v, w} R X) (ind : P → ℤ)
  (cl : ∀ x y, Q x y → Path.Homotopic.Quotient (pt x) (pt y)) (ε : ∀ x y, Q x y →₀ R)

/-! ### The boundary -/

section Boundary

/-- **The component from `x` to `y` of the boundary with coefficients in `L`**: if
`ind x = ind y + 1`, the sum over the connecting objects `q` from `x` to `y` of the transports
`L(pt x) → L(pt y)` along their path classes, with the weights `ε x y q`. It is zero if the indices
are not consecutive. -/
noncomputable def twistedBoundaryMap (x y : P) :
    L.obj (FundamentalGroupoid.mk (pt x)) →ₗ[R] L.obj (FundamentalGroupoid.mk (pt y)) :=
  if ind x = ind y + 1 then (ε x y).sum fun q r ↦ r • (transport L (cl x y q)).toLinearMap else 0

variable {ind} {x y : P}

/-- Between consecutive indices, the component of the boundary is the weighted sum of the
transports along the connecting objects. -/
theorem twistedBoundaryMap_of_eq_add_one (hxy : ind x = ind y + 1) :
    twistedBoundaryMap L ind cl ε x y =
      (ε x y).sum fun q r ↦ r • (transport L (cl x y q)).toLinearMap :=
  ite_eq_left hxy

/-- Between consecutive indices, the component of the boundary sends `a ∈ L(pt x)` to the weighted
sum of its transports along the connecting objects. -/
theorem twistedBoundaryMap_apply_of_eq_add_one (hxy : ind x = ind y + 1)
    (a : L.obj (FundamentalGroupoid.mk (pt x))) :
    twistedBoundaryMap L ind cl ε x y a = (ε x y).sum fun q r ↦ r • transport L (cl x y q) a := by
  simp only [twistedBoundaryMap_of_eq_add_one _ _ _ hxy, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]

/-- The boundary has no component between generators whose indices are not consecutive. -/
theorem twistedBoundaryMap_of_ne_add_one (hxy : ind x ≠ ind y + 1) :
    twistedBoundaryMap L ind cl ε x y = 0 :=
  ite_eq_right hxy

/-- **With constant coefficients the boundary counts the connecting objects**: between consecutive
indices, its component is the multiplication by the sum of the weights. -/
theorem twistedBoundaryMap_constantFunctor (hxy : ind x = ind y + 1) (A : ModuleCat.{w} R)
    (a : A) :
    twistedBoundaryMap ((constantFunctor _).obj A) ind cl ε x y a =
      ((ε x y).sum fun _ r ↦ r) • a := by
  refine (twistedBoundaryMap_apply_of_eq_add_one _ _ _ hxy _).trans ?_
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [transport_constantFunctor]
  -- The fibres of the constant system are `A` by definition.
  rfl

variable {L K} in
/-- The components of the boundary are natural in the local system. -/
theorem twistedBoundaryMap_naturality (η : L ⟶ K) (a : L.obj (FundamentalGroupoid.mk (pt x))) :
    η.app (FundamentalGroupoid.mk (pt y)) (twistedBoundaryMap L ind cl ε x y a) =
      twistedBoundaryMap K ind cl ε x y (η.app (FundamentalGroupoid.mk (pt x)) a) := by
  by_cases hxy : ind x = ind y + 1
  · simp only [twistedBoundaryMap_apply_of_eq_add_one _ _ _ hxy, Finsupp.sum, map_sum, map_smul]
    exact Finset.sum_congr rfl fun q _ ↦ congrArg _ (transport_naturality η (cl x y q) a)
  · simp only [twistedBoundaryMap_of_ne_add_one _ _ _ hxy, LinearMap.zero_apply, map_zero]

variable [Fintype P]

variable (ind) in
/-- **The boundary with coefficients in a local system** `L`, with the path classes `cl` and the
weights `ε`, on the families `c` with `c x ∈ L(pt x)` for each generator `x`. -/
noncomputable def twistedBoundary :
    ((x : P) → L.obj (FundamentalGroupoid.mk (pt x))) →ₗ[R]
      ((y : P) → L.obj (FundamentalGroupoid.mk (pt y))) :=
  LinearMap.pi fun y ↦ ∑ x, twistedBoundaryMap L ind cl ε x y ∘ₗ LinearMap.proj x

/-- The value at `y` of the boundary is the sum of its components ending at `y`. -/
theorem twistedBoundary_apply (c : (x : P) → L.obj (FundamentalGroupoid.mk (pt x))) (y : P) :
    twistedBoundary L ind cl ε c y = ∑ x, twistedBoundaryMap L ind cl ε x y (c x) := by
  simp [twistedBoundary]

/-- The boundary of a chain supported at the generator `x` has as value at `y` its component from
`x` to `y`. -/
@[simp]
theorem twistedBoundary_single_apply [DecidableEq P] (x : P)
    (a : L.obj (FundamentalGroupoid.mk (pt x))) (y : P) :
    twistedBoundary L ind cl ε (Pi.single x a) y = twistedBoundaryMap L ind cl ε x y a := by
  rw [twistedBoundary_apply, Finset.sum_eq_single x (fun x' _ hx' ↦ by
    rw [Pi.single_eq_of_ne hx', map_zero]) (by simp), Pi.single_eq_same]

/-- **The boundary lowers the index by one**: it raises by one the degree in which a generator `x`
sits in degree `-ind x`. -/
theorem isHomogeneous_twistedBoundary :
    LinearMap.IsHomogeneous (twistedBoundary L ind cl ε) (piDegreePiece R _ fun x ↦ -ind x)
      (piDegreePiece R _ fun x ↦ -ind x) 1 := by
  refine LinearMap.isHomogeneous_def.2 fun n c hc ↦ ?_
  rw [mem_piDegreePiece_iff] at hc ⊢
  intro y hy
  rw [twistedBoundary_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hxy : ind x = ind y + 1
  · rw [hc x (by omega), map_zero]
  · rw [twistedBoundaryMap_of_ne_add_one _ _ _ hxy, LinearMap.zero_apply]

variable {L K} in
/-- The boundary is natural in the local system. -/
theorem twistedBoundary_piMap (η : L ⟶ K) (c : (x : P) → L.obj (FundamentalGroupoid.mk (pt x))) :
    twistedBoundary K ind cl ε
        (LinearMap.piMap (fun x ↦ (η.app (FundamentalGroupoid.mk (pt x))).hom) c) =
      LinearMap.piMap (fun x ↦ (η.app (FundamentalGroupoid.mk (pt x))).hom)
        (twistedBoundary L ind cl ε c) := by
  funext y
  simp only [twistedBoundary_apply, LinearMap.coe_piMap, Pi.map_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ (twistedBoundaryMap_naturality cl ε η (c x)).symm

end Boundary

/-! ### The complex -/

section Complex

variable [Fintype P]

/-- **The complex with coefficients in a local system** `L`, for path classes `cl` and weights `ε`
whose boundary `TauCeti.LocalCoefficientSystem.twistedBoundary` squares to zero. It is written in
the cohomological grading: its term of degree `n` is the module of families `c` with
`c x ∈ L(pt x)`, supported on the generators `x` of index `-n`. Its body is exposed so that
comparisons of graded complexes apply to it. -/
@[expose] noncomputable def twistedComplex
    (hsq : ∀ c, twistedBoundary L ind cl ε (twistedBoundary L ind cl ε c) = 0) :
    CochainComplex (ModuleCat.{max uP w} R) ℤ :=
  gradedCochainComplex _ (twistedBoundary L ind cl ε) (isHomogeneous_twistedBoundary L cl ε)
    fun _ c ↦ hsq c

variable {L K ind cl ε}
  (hL : ∀ c, twistedBoundary L ind cl ε (twistedBoundary L ind cl ε c) = 0)
  (hK : ∀ c, twistedBoundary K ind cl ε (twistedBoundary K ind cl ε c) = 0)

/-- The term of degree `n` of the complex with coefficients in `L` is the module of families
supported on the generators of index `-n`. -/
@[expose] noncomputable def twistedComplexXEquiv (n : ℤ) :
    (twistedComplex L ind cl ε hL).X n ≃ₗ[R]
      piDegreePiece R (fun x : P ↦ L.obj (FundamentalGroupoid.mk (pt x))) (fun x ↦ -ind x) n :=
  gradedCochainComplexXEquiv n

/-- Under `twistedComplexXEquiv`, the differential of the complex with coefficients in `L` is the
boundary `twistedBoundary`. -/
theorem twistedComplexXEquiv_d_of_add_one_eq {n n' : ℤ} (hn : n + 1 = n')
    (c : (twistedComplex L ind cl ε hL).X n) :
    (twistedComplexXEquiv hL n' (((twistedComplex L ind cl ε hL).d n n').hom c) :
        ∀ x, L.obj (FundamentalGroupoid.mk (pt x))) =
      twistedBoundary L ind cl ε (twistedComplexXEquiv hL n c) :=
  gradedCochainComplexXEquiv_d_of_add_one_eq hn c

variable {hL hK} in
/-- Two cochain maps into the complex with coefficients in `L` agree when their values, read as
families, agree in every degree. -/
theorem twistedComplex_hom_ext {C : CochainComplex (ModuleCat.{max uP w} R) ℤ}
    {φ ψ : C ⟶ twistedComplex L ind cl ε hL}
    (h : ∀ n (c : C.X n), (twistedComplexXEquiv hL n ((φ.f n).hom c) :
        ∀ x : P, L.obj (FundamentalGroupoid.mk (pt x))) =
      twistedComplexXEquiv hL n ((ψ.f n).hom c)) : φ = ψ := by
  ext n c
  exact (twistedComplexXEquiv hL n).injective (Subtype.ext (h n c))

/-- **The complex is functorial in the local system**: a morphism `η : L ⟶ K` acts on the value of
a chain at every generator. -/
noncomputable def twistedComplexMap (η : L ⟶ K) :
    twistedComplex L ind cl ε hL ⟶ twistedComplex K ind cl ε hK :=
  gradedCochainComplexHom (LinearMap.piMap fun x ↦ (η.app (FundamentalGroupoid.mk (pt x))).hom)
    (LinearMap.isHomogeneous_def.2 fun n _ hc ↦ by
      simpa only [add_zero] using piMap_mem_piDegreePiece _ hc)
    fun _ c ↦ twistedBoundary_piMap cl ε η c

/-- Under `twistedComplexXEquiv`, the cochain map of a morphism of local systems applies the
morphism at every generator. -/
@[simp]
theorem twistedComplexXEquiv_twistedComplexMap_f (η : L ⟶ K) (n : ℤ)
    (c : (twistedComplex L ind cl ε hL).X n) (x : P) :
    (twistedComplexXEquiv hK n (((twistedComplexMap hL hK η).f n).hom c) :
        ∀ x, K.obj (FundamentalGroupoid.mk (pt x))) x =
      η.app (FundamentalGroupoid.mk (pt x))
        ((twistedComplexXEquiv hL n c : ∀ x, L.obj (FundamentalGroupoid.mk (pt x))) x) :=
  congrFun (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n c) x

/-- The cochain map of the identity of a local system is the identity. -/
@[simp]
theorem twistedComplexMap_id : twistedComplexMap hL hL (𝟙 L) = 𝟙 _ :=
  twistedComplex_hom_ext fun n c ↦ funext fun x ↦ by
    simp only [twistedComplexXEquiv_twistedComplexMap_f, HomologicalComplex.id_f,
      ModuleCat.hom_id, LinearMap.id_apply, NatTrans.id_app]

/-- The cochain map of a composite of morphisms of local systems is the composite of their cochain
maps. -/
@[reassoc]
theorem twistedComplexMap_comp {N : LocalCoefficientSystem.{u, v, w} R X}
    (hN : ∀ c, twistedBoundary N ind cl ε (twistedBoundary N ind cl ε c) = 0)
    (η : L ⟶ K) (θ : K ⟶ N) :
    twistedComplexMap hL hN (η ≫ θ) = twistedComplexMap hL hK η ≫ twistedComplexMap hK hN θ :=
  twistedComplex_hom_ext fun n c ↦ funext fun x ↦ by
    simp only [twistedComplexXEquiv_twistedComplexMap_f, HomologicalComplex.comp_f,
      ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.comp_app]

end Complex

end TauCeti.LocalCoefficientSystem
