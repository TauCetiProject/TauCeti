/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.Algebra.Category.CommAlgCat.Fppf
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# `GL_N` modulo the stabilizer of a coordinate subspace is a Grassmannian

Let `R` be a commutative ring and `S` a set of coordinates of `Rᴺ`. Write `F_S` for the coordinate
subspace of the vectors supported on `S`, and let `w` be a weight whose weight parabolic `P_w` is
the stabilizer of `F_S`: `w i < w j` exactly when `i ∉ S` and `j ∈ S`. This file proves that the
orbit map `g ↦ g · F_S` identifies the fppf homogeneous quotient `GL_N / P_w` with the
Grassmannian scheme `Module.Grassmannian.scheme R Rᴺ #Sᶜ` of quotients of rank `#Sᶜ` of `Rᴺ`:

```text
GL_N / P_w ≅ Gr(#Sᶜ, Rᴺ).
```

In particular, the quotient of `GL_(n+1)` by the maximal standard parabolic `P_({a}ᶜ)`, the
stabilizer of the span of `e₀, …, e_a`, is the Grassmannian of direct summands of rank `a + 1`.

The isomorphism comes from the recognition criterion
`TauCeti.CommHopfAlgCat.isIso_fppfHomogeneousQuotientHomEquiv_symm`, not from a bijection on
points over a field. Over an `R`-algebra `A`, the orbit point `g · F_S` is the kernel of
`v ↦ (g⁻¹ v)|_(Sᶜ)` (`TauCeti.GeneralLinear.grassmannianOrbitPoint`). Two matrices give the same
point exactly when they differ by a point of the stabilizer
(`TauCeti.GeneralLinear.grassmannianOrbitPoint_eq_iff`). The orbit map is not surjective on points:
a point of the Grassmannian is an orbit point only when its kernel is free with a free complement.
It is so on each standard chart, the open where the images of `#Sᶜ` standard basis vectors form a
basis of the quotient. On such a chart, given by a map `φ` with `φ (e_(σ i)) = eᵢ`, an explicit
automorphism of `Aᴺ` carries `ker φ` onto `F_S`. The standard charts cover `Spec A`
(`Module.Grassmannian.iSup_chartLocus_eq_top`), so every point becomes an orbit point over the
product of the localizations of a finite Zariski cover. That extension is faithfully flat and
finitely presented (`TauCeti.GeneralLinear.exists_faithfullyFlat_grassmannianOrbitPoint_eq`).

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `grassmannianOrbitPoint R S g`: the point `g · F_S` of the Grassmannian over `A`.
* `grassmannianOrbitPoint_eq_iff`: `g · F_S = g' · F_S` exactly when `g⁻¹ g'` stabilizes `F_S`.
* `map_grassmannianOrbitPoint`: naturality in the value algebra.
* `exists_faithfullyFlat_grassmannianOrbitPoint_eq`: every point of the Grassmannian becomes an
  orbit point after a faithfully flat, finitely presented extension.
* `grassmannianOrbitPoints`: the orbit map on functors of points, locally surjective for the fppf
  topology (`isLocallySurjective_grassmannianOrbitPoints`).
* `fppfHomogeneousQuotientIsoGrassmannian`: **`GL_N / P_w` is represented by the Grassmannian
  scheme.**
* `fppfHomogeneousQuotientStandardWeightIsoGrassmannian`: `GL_(n+1)/P_({a}ᶜ)` is the Grassmannian
  of quotients of rank `n - a`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c and Proposition 5.22 for homogeneous quotients.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its standard charts.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §30.1, for the standard parabolics.
-/

public section

open CategoryTheory AlgebraicGeometry Matrix Module Module.Grassmannian TensorProduct

namespace TauCeti.GeneralLinear

universe u v

section LinearAlgebra

variable {B : Type*} [CommRing B] {N q : ℕ}

/-- The automorphism behind `exists_linearEquiv_forall_eq_zero_iff`, built from bijections
`τ : Sᶜ ≃ Fin q` and `ρ : S ≃ Tᶜ`, where `T` contains the coordinates `σ i`. With the section
`s u = ∑ uᵢ e_(σ i)` of `ψ` and the projection `π = 1 - s ψ` onto `ker ψ`, the automorphism has
coordinates `ψ v (τ i)` for `i ∉ S` and `π v (ρ i)` for `i ∈ S`. -/
private theorem exists_linearEquiv_forall_eq_zero_iff_of_equiv {S T : Finset (Fin N)}
    (σ : Fin q → Fin N) (hσ : ∀ l, σ l ∈ T) (τ : {i // i ∉ S} ≃ Fin q)
    (ρ : {i // i ∈ S} ≃ {t // t ∉ T}) (ψ : (Fin N → B) →ₗ[B] (Fin q → B))
    (hψ : ∀ i, ψ (Pi.single (σ i) 1) = Pi.single i 1) :
    ∃ k : (Fin N → B) ≃ₗ[B] (Fin N → B), ∀ v, (∀ i ∉ S, k v i = 0) ↔ ψ v = 0 := by
  classical
  let s : (Fin q → B) →ₗ[B] (Fin N → B) := Fintype.linearCombination B fun i ↦ Pi.single (σ i) 1
  have hψs (u : Fin q → B) : ψ (s u) = u := by
    funext l
    simp [s, Fintype.linearCombination_apply, hψ, Pi.single_apply]
  have hs (u : Fin q → B) (t : Fin N) (ht : t ∉ T) : s u t = 0 := by
    simp only [s, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ (ht (h ▸ hσ l)).elim
  let π : (Fin N → B) →ₗ[B] (Fin N → B) := LinearMap.id - s ∘ₗ ψ
  let k : (Fin N → B) →ₗ[B] (Fin N → B) := LinearMap.pi fun i ↦
    if h : i ∈ S then LinearMap.proj (ρ ⟨i, h⟩).val ∘ₗ π else LinearMap.proj (τ ⟨i, h⟩) ∘ₗ ψ
  have hk (v : Fin N → B) (i : Fin N) :
      k v i = if h : i ∈ S then π v (ρ ⟨i, h⟩).val else ψ v (τ ⟨i, h⟩) := by
    simp only [k, LinearMap.pi_apply]
    split_ifs <;> rfl
  -- `k` is onto: `y` is the image of `π v₀ + s (y ∘ τ⁻¹)`, with `v₀` the `ρ`-transport of `y|_S`
  have hsurj : Function.Surjective k := by
    intro y
    let v₀ : Fin N → B := fun t ↦ if h : t ∈ T then 0 else y (ρ.symm ⟨t, h⟩).val
    refine ⟨π v₀ + s fun l ↦ y (τ.symm l).val, funext fun i ↦ ?_⟩
    rw [hk]
    split_ifs with h
    · have ht := (ρ ⟨i, h⟩).property
      simp [π, hψs, hs _ _ ht, v₀, ht]
    · simp [π, hψs]
  let e := LinearEquiv.ofBijective k
    ⟨OrzechProperty.injective_of_surjective_endomorphism k hsurj, hsurj⟩
  have he (v : Fin N → B) : e v = k v := rfl
  refine ⟨e, fun v ↦ ⟨fun h ↦ funext fun l ↦ ?_, fun h i hi ↦ ?_⟩⟩
  · have := h (τ.symm l) (τ.symm l).property
    rw [he, hk] at this
    simpa [(τ.symm l).property] using this
  · simp [he, hk, hi, h]

/-- **The linear algebra of a chart.** Let `ψ : Bᴺ → B^q` be a linear map sending the standard
basis vectors `e_(σ i)` to the standard basis vectors `e_i`, and let `S` be a set of coordinates
whose complement has `q` elements. Then some automorphism `k` of `Bᴺ` carries the kernel of `ψ`
onto the coordinate subspace of the vectors supported on `S`. -/
private theorem exists_linearEquiv_forall_eq_zero_iff (S : Finset (Fin N)) (hq : Sᶜ.card = q)
    (σ : Fin q → Fin N) (ψ : (Fin N → B) →ₗ[B] (Fin q → B))
    (hψ : ∀ i, ψ (Pi.single (σ i) 1) = Pi.single i 1) :
    ∃ k : (Fin N → B) ≃ₗ[B] (Fin N → B), ∀ v, (∀ i ∉ S, k v i = 0) ↔ ψ v = 0 := by
  classical
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨LinearEquiv.refl _ _, fun v ↦ iff_of_true (fun _ _ ↦ Subsingleton.elim _ _)
      (Subsingleton.elim _ _)⟩
  -- over a nontrivial ring the `e_(σ i)` are distinct, so `T = σ(Fin q)` has `q` elements
  have hσ : Function.Injective σ := fun i j hij ↦ by
    by_contra hne
    have h := congrFun ((hψ i).symm.trans (hij ▸ hψ j)) i
    simp [hne] at h
  let T : Finset (Fin N) := Finset.univ.image σ
  have hT : T.card = q := by simp [T, Finset.card_image_of_injective _ hσ]
  have hS := S.card_le_univ
  rw [Fintype.card_fin] at hS
  refine exists_linearEquiv_forall_eq_zero_iff_of_equiv (T := T) σ (fun l ↦ by simp [T])
    (Fintype.equivFinOfCardEq ?_) (Fintype.equivOfCardEq ?_) ψ hψ
  · rw [Fintype.card_subtype_compl, Fintype.card_coe, ← hq, Finset.card_compl, Fintype.card_fin]
  · rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, hT, ← hq,
      Finset.card_compl, Fintype.card_fin]
    omega

end LinearAlgebra

section OrbitPoint

variable (R : Type u) [CommRing R] {N : ℕ} (S : Finset (Fin N)) {A B : Type v} [CommRing A]
  [Algebra R A] [CommRing B] [Algebra R B]

/-- The surjection `A ⊗[R] Rᴺ ≅ Aᴺ → A^(Sᶜ)`, `v ↦ (g⁻¹ v)|_(Sᶜ)`, whose kernel is the image under
`g` of the coordinate subspace of the vectors supported on `S`. -/
private noncomputable def orbitQuotientMap (g : GL (Fin N) A) :
    A ⊗[R] (Fin N → R) →ₗ[A] ({i // i ∉ S} → A) :=
  LinearMap.funLeft A A Subtype.val ∘ₗ (↑g⁻¹ : Matrix (Fin N) (Fin N) A).mulVecLin ∘ₗ
    (TensorProduct.piScalarRight R A A (Fin N)).toLinearMap

private theorem orbitQuotientMap_surjective (g : GL (Fin N) A) :
    Function.Surjective (orbitQuotientMap R S g) := by
  refine (LinearMap.funLeft_surjective_of_injective A A _ Subtype.val_injective).comp
    (Function.Surjective.comp ((fun v ↦ ⟨(↑g : Matrix (Fin N) (Fin N) A) *ᵥ v, ?_⟩ :
      Function.Surjective (↑g⁻¹ : Matrix (Fin N) (Fin N) A).mulVecLin))
      (TensorProduct.piScalarRight R A A (Fin N)).surjective)
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]

private theorem rankAtStalk_fun_compl (p : PrimeSpectrum A) :
    rankAtStalk (R := A) ({i // i ∉ S} → A) p = Sᶜ.card := by
  have : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨p⟩
  rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_compl, Nat.cast_id]

/-- **The orbit point `g · F_S`.** For an invertible matrix `g` over `A` and a set `S` of
coordinates, the image under `g` of the coordinate subspace `F_S ⊆ Aᴺ` of the vectors supported on
`S`, as a point of the Grassmannian of quotients of rank `#Sᶜ` of `A ⊗[R] Rᴺ ≅ Aᴺ`. It is the
kernel of `v ↦ (g⁻¹ v)|_(Sᶜ)` (`mem_grassmannianOrbitPoint_iff`). -/
noncomputable def grassmannianOrbitPoint (g : GL (Fin N) A) :
    G(Sᶜ.card, A ⊗[R] (Fin N → R); A) :=
  ofSurjective (orbitQuotientMap R S g) (orbitQuotientMap_surjective R S g)
    (rankAtStalk_fun_compl S)

variable {R S}

/-- A vector lies in `g · F_S` exactly when `g⁻¹` carries it to a vector supported on `S`. -/
theorem mem_grassmannianOrbitPoint_iff (g : GL (Fin N) A) (x : A ⊗[R] (Fin N → R)) :
    x ∈ (grassmannianOrbitPoint R S g).toSubmodule ↔
      ∀ i ∉ S, ((↑g⁻¹ : Matrix (Fin N) (Fin N) A) *ᵥ
        TensorProduct.piScalarRight R A A (Fin N) x) i = 0 := by
  simp [grassmannianOrbitPoint, orbitQuotientMap, funext_iff]

/-- **The fibres of the orbit map.** Two invertible matrices `g` and `g'` carry `F_S` to the same
submodule exactly when `g⁻¹ g'` stabilizes `F_S`, that is, when its `(i, j)` entry vanishes for
`i ∉ S` and `j ∈ S`. -/
theorem grassmannianOrbitPoint_eq_iff (g g' : GL (Fin N) A) :
    grassmannianOrbitPoint R S g = grassmannianOrbitPoint R S g' ↔
      ∀ i ∉ S, ∀ j ∈ S, (↑(g⁻¹ * g') : Matrix (Fin N) (Fin N) A) i j = 0 := by
  constructor
  · intro h i hi j hj
    -- `g' eⱼ` lies in `g' · F_S = g · F_S`
    have hx : (TensorProduct.piScalarRight R A A (Fin N)).symm (↑g' *ᵥ Pi.single j 1) ∈
        (grassmannianOrbitPoint R S g').toSubmodule := by
      rw [mem_grassmannianOrbitPoint_iff, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
        ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one,
        Matrix.one_mulVec]
      intro i hi
      exact Pi.single_eq_of_ne (by rintro rfl; exact hi hj) _
    rw [← h, mem_grassmannianOrbitPoint_iff, LinearEquiv.apply_symm_apply,
      Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul] at hx
    simpa [Matrix.mulVec_single_one] using hx i hi
  · intro h
    refine (Grassmannian.eq_of_le fun x hx ↦ ?_).symm
    rw [mem_grassmannianOrbitPoint_iff] at hx ⊢
    intro i hi
    set v := TensorProduct.piScalarRight R A A (Fin N) x
    have hv : (↑g⁻¹ : Matrix (Fin N) (Fin N) A) *ᵥ v =
        (↑(g⁻¹ * g') : Matrix (Fin N) (Fin N) A) *ᵥ ((↑g'⁻¹ : Matrix (Fin N) (Fin N) A) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel_right]
    rw [hv, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · rw [h i hi j hj, zero_mul]
    · rw [hx j hj, mul_zero]

/-- **Naturality of the orbit point.** Base change along `f : A →ₐ[R] B` carries `g · F_S` to
`f(g) · F_S`. -/
theorem map_grassmannianOrbitPoint (f : A →ₐ[R] B) (g : GL (Fin N) A) :
    map f (grassmannianOrbitPoint R S g) =
      grassmannianOrbitPoint R S (Matrix.GeneralLinearGroup.map (f : A →+* B) g) := by
  refine Grassmannian.eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_grassmannianOrbitPoint_iff] at hx ⊢
  intro i hi
  have hg : (↑(GeneralLinearGroup.map (f : A →+* B) g)⁻¹ : Matrix (Fin N) (Fin N) B) =
      (↑g⁻¹ : Matrix (Fin N) (Fin N) A).map f := by
    rw [← map_inv]
    rfl
  have h := RingHom.map_mulVec (f : A →+* B) (↑g⁻¹ : Matrix (Fin N) (Fin N) A)
    (TensorProduct.piScalarRight R A A (Fin N) x) i
  rw [hx i hi, map_zero] at h
  rw [TensorProduct.piScalarRight_rTensor A, hg]
  exact h.symm

end OrbitPoint

section Lift

variable {R : Type u} [CommRing R] {N : ℕ} {S : Finset (Fin N)} {A : Type u} [CommRing A]
  [Algebra R A]

/-- **Points of a standard chart are orbit points.** A point `W` in the chart at a family of
standard basis vectors `e_(σ i)` is `g · F_S` for some invertible matrix `g`. -/
private theorem exists_grassmannianOrbitPoint_eq_of_mem_chart
    (W : G(Sᶜ.card, A ⊗[R] (Fin N → R); A)) (σ : Fin Sᶜ.card → Fin N)
    (hW : W ∈ chart A fun i ↦ (1 : A) ⊗ₜ[R] (Pi.single (σ i) 1 : Fin N → R)) :
    ∃ g : GL (Fin N) A, grassmannianOrbitPoint R S g = W := by
  let e := TensorProduct.piScalarRight R A A (Fin N)
  let φ := (chartEquiv A _ ⟨W, hW⟩).val
  have he (j : Fin N) : e.symm (Pi.single j 1) = (1 : A) ⊗ₜ[R] (Pi.single j 1 : Fin N → R) :=
    TensorProduct.piScalarRight_symm_single R A A (Fin N) 1 j
  obtain ⟨k, hk⟩ := exists_linearEquiv_forall_eq_zero_iff S rfl σ (φ ∘ₗ e.symm.toLinearMap)
    fun i ↦ by simp [he, φ]
  let g : GL (Fin N) A :=
    (GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv k))⁻¹
  have hg (v : Fin N → A) : (↑g⁻¹ : Matrix (Fin N) (Fin N) A) *ᵥ v = k v := by
    rw [inv_inv, ← Matrix.mulVecLin_apply, ← GeneralLinearGroup.toLin_apply,
      MulEquiv.apply_symm_apply]
    -- the general linear element `ofLinearEquiv k` acts as `k`
    rfl
  refine ⟨g, Grassmannian.ext ?_⟩
  ext x
  rw [mem_grassmannianOrbitPoint_iff, hg, hk, ← ker_chartEquiv_apply _ ⟨W, hW⟩]
  -- the goal applies `φ ∘ₗ e.symm` to `e x`, where `e` is a local abbreviation
  change φ (e.symm (e x)) = 0 ↔ _
  rw [LinearEquiv.symm_apply_apply, LinearMap.mem_ker]

/-- **Points lift Zariski-locally.** For every point `W` of the Grassmannian over `A` there are
finitely many elements of `A` generating the unit ideal such that, for each of them `c`, the image
of `W` over `A[1/c]` is an orbit point `g · F_S`. -/
private theorem exists_span_eq_top_forall_exists_grassmannianOrbitPoint_eq
    (W : G(Sᶜ.card, A ⊗[R] (Fin N → R); A)) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ c ∈ s,
      ∃ g : GL (Fin N) (Localization.Away c), grassmannianOrbitPoint R S g =
        map (IsScalarTower.toAlgHom R A (Localization.Away c)) W := by
  let v : Fin N → A ⊗[R] (Fin N → R) := fun j ↦ (1 : A) ⊗ₜ[R] (Pi.single j 1 : Fin N → R)
  have hv : W.toSubmodule ⊔ Submodule.span A (Set.range v) = ⊤ := by
    have : v = Algebra.TensorProduct.basis A (Pi.basisFun R (Fin N)) := by
      funext j
      simp [v, Algebra.TensorProduct.basis_apply]
    rw [this, Basis.span_eq, sup_top_eq]
  have h := iSup_chartLocus_eq_top W v hv
  rw [Ideal.iSup_eq_span, Ideal.span_eq_top_iff_finite] at h
  obtain ⟨s, hs, hspan⟩ := h
  refine ⟨s, hspan, fun c hc ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp (hs hc)
  refine exists_grassmannianOrbitPoint_eq_of_mem_chart _ σ ((map_mem_chart_iff _ W _).mpr ?_)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hσ)
    (IsLocalization.Away.algebraMap_isUnit c)

variable (R S) in
/-- **Points of the Grassmannian lift to `GL_N` fppf-locally.** Every point `W` of the
Grassmannian of quotients of rank `#Sᶜ` of `A ⊗[R] Rᴺ` becomes an orbit point `g · F_S` after a
faithfully flat, finitely presented extension of `A`: the product of the localizations of a finite
Zariski cover of `Spec A` by standard charts. -/
theorem exists_faithfullyFlat_grassmannianOrbitPoint_eq
    (W : G(Sᶜ.card, A ⊗[R] (Fin N → R); A)) :
    ∃ (B : CommAlgCat.{u} R) (φ : A →ₐ[R] B) (g : GL (Fin N) B),
      φ.toRingHom.FaithfullyFlat ∧ φ.toRingHom.FinitePresentation ∧
        grassmannianOrbitPoint R S g = map φ W := by
  obtain ⟨s, hs, h⟩ := exists_span_eq_top_forall_exists_grassmannianOrbitPoint_eq (S := S) W
  choose g hg using h
  let L : s → Type u := fun c ↦ Localization.Away (c : A)
  let φ : A →ₐ[R] ∀ c, L c := AlgHom.pi fun c ↦ IsScalarTower.toAlgHom R A (L c)
  have hφ : φ.toRingHom = RingHom.pi fun c : s ↦ algebraMap A (L c) := by
    ext
    simp [φ, L]
  -- the matrix over the product whose components are the local lifts
  let G : GL (Fin N) (∀ c, L c) := Units.mapEquiv Matrix.piRingEquiv.symm.toMulEquiv
    (MulEquiv.piUnits.symm fun c ↦ g c c.property)
  refine ⟨CommAlgCat.of R (∀ c, L c), φ, G, ?_, ?_, ?_⟩
  · rw [hφ]
    refine RingHom.FaithfullyFlat.pi_algebraMap_localizationAway _ ?_
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  · have (c : s) : Algebra.FinitePresentation A (L c) :=
      IsLocalization.Away.finitePresentation (c : A)
    rw [hφ]
    exact RingHom.finitePresentation_algebraMap.2 inferInstance
  · refine eq_of_forall_map_evalAlgHom fun c ↦ ?_
    have hG : GeneralLinearGroup.map (Pi.evalAlgHom R L c : (∀ c, L c) →+* L c) G =
        g c c.property :=
      Units.ext rfl
    rw [map_grassmannianOrbitPoint, hG, hg, ← Grassmannian.map_comp]
    rfl

end Lift

section Quotient

open Opposite

variable (R : Type u) [CommRing R] {N : ℕ} (S : Finset (Fin N))

variable {R} in
/-- The orbit point `g · F_S` of a point `g` of `GL_N` with values in `A`, as an `A`-valued point
of the Grassmannian scheme over `Spec R`. -/
private noncomputable def grassmannianOrbitHom {A : CommAlgCat.{u} R}
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    (algSpec (.of R)).obj (op A) ⟶ Over.mk (Grassmannian.toSpec R (Fin N → R) Sᶜ.card) :=
  Over.homMk (toSchemeHom (grassmannianOrbitPoint R S (pointsMulEquiv N g)))
    (toSchemeHom_toSpec _)

variable {R S} in
private theorem grassmannianOrbitHom_mapValue {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    grassmannianOrbitHom S (AlgHom.mapValue (H := coordinateHopfAlgebra R N) φ.hom g) =
      (algSpec (.of R)).map φ.op ≫ grassmannianOrbitHom S g := by
  refine Over.OverMorphism.ext ?_
  -- `φ` is `CommAlgCat.ofHom φ.hom` up to eta, the form `algSpec_map_left_ofAlgHom` rewrites
  change toSchemeHom _ = ((algSpec (.of R)).map (CommAlgCat.ofHom φ.hom).op).left ≫ toSchemeHom _
  rw [algSpec_map_left_ofAlgHom, pointsMulEquiv_mapValue, ← map_grassmannianOrbitPoint]
  exact toSchemeHom_map _ _

variable {R S} in
private theorem grassmannianOrbitHom_eq_iff {α : Type*} [LinearOrder α] {w : Fin N → α}
    (hw : ∀ i j, w i < w j ↔ i ∉ S ∧ j ∈ S) {A : CommAlgCat.{u} R}
    (g g' : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    grassmannianOrbitHom S g = grassmannianOrbitHom S g' ↔
      g⁻¹ * g' ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) A := by
  refine Iff.trans ?_
    (mem_weightParabolicDefiningPointsSubgroup_iff_blockTriangular R w (A := A) (g⁻¹ * g')).symm
  rw [map_mul, map_inv]
  refine ⟨fun h ↦ ?_, fun h ↦ Over.OverMorphism.ext ?_⟩
  · have h := toSchemeHom_injective (congrArg Over.Hom.left h)
    rw [grassmannianOrbitPoint_eq_iff] at h
    intro i j hij
    have hij := (hw i j).mp (OrderDual.toDual_lt_toDual.mp hij)
    exact h i hij.1 j hij.2
  · refine congrArg toSchemeHom ((grassmannianOrbitPoint_eq_iff _ _).mpr fun i hi j hj ↦ ?_)
    exact h (OrderDual.toDual_lt_toDual.mpr ((hw i j).mpr ⟨hi, hj⟩))

/-- **The orbit map of `F_S` on functors of points.** A point `g` of `GL_N` with values in an
`R`-algebra `A` is sent to the point `g · F_S` of the Grassmannian scheme of quotients of rank `#Sᶜ`
of `Rᴺ`. -/
noncomputable def grassmannianOrbitPoints :
    HopfAlgebra.pointsPresheaf (coordinateHopfAlgebra R N) ⋙ uliftFunctor.{u + 1, u} ⟶
      (CommAlgCat.pointsSheaf (Over.mk (Grassmannian.toSpec R (Fin N → R) Sᶜ.card))).obj where
  app A := ↾fun g ↦ ULift.up (grassmannianOrbitHom S g.down)
  naturality A B χ := by
    ext ⟨g⟩
    exact congrArg ULift.up (grassmannianOrbitHom_mapValue χ.unop.unop g)

/-- The orbit map of `F_S` sends a point `g` of `GL_N` to the morphism classifying `g · F_S`. -/
theorem grassmannianOrbitPoints_app_apply (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A.unop.unop) :
    ((grassmannianOrbitPoints R S).app A (ULift.up g)).down.left =
      toSchemeHom (grassmannianOrbitPoint R S (pointsMulEquiv N g)) :=
  (rfl)

/-- **The orbit map is an fppf epimorphism.** Every point of the Grassmannian lifts to `GL_N`
after a faithfully flat, finitely presented extension of its value algebra
(`exists_faithfullyFlat_grassmannianOrbitPoint_eq`). -/
instance isLocallySurjective_grassmannianOrbitPoints :
    Presheaf.IsLocallySurjective (CommAlgCat.fppfTopology R) (grassmannianOrbitPoints R S) where
  imageSieve_mem {U} y := by
    obtain ⟨y⟩ := y
    obtain ⟨W, hW⟩ := (schemeHomEquiv R (Fin N → R) Sᶜ.card U.unop).surjective
      ⟨y.left, Over.w y⟩
    obtain ⟨B, φ, g, hflat, hfp, hg⟩ := exists_faithfullyFlat_grassmannianOrbitPoint_eq R S W
    refine GrothendieckTopology.superset_covering _ ?_
      (CommAlgCat.generate_singleton_op_mem_fppfTopology (CommAlgCat.ofHom φ) hflat hfp)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    refine ⟨ULift.up ((pointsMulEquiv N).symm g), congrArg ULift.up (Over.OverMorphism.ext ?_)⟩
    -- unfold the orbit map and the restriction of points of the sheaf (`pointsSheaf_obj_map`)
    change toSchemeHom (grassmannianOrbitPoint R S (pointsMulEquiv N ((pointsMulEquiv N).symm g))) =
      ((algSpec (.of R)).map (CommAlgCat.ofHom φ).op).left ≫ y.left
    rw [MulEquiv.apply_symm_apply, hg, algSpec_map_left_ofAlgHom, toSchemeHom_map,
      ← coe_schemeHomEquiv_apply, hW]
    rfl

variable {α : Type*} [LinearOrder α] (w : Fin N → α) (hw : ∀ i j, w i < w j ↔ i ∉ S ∧ j ∈ S)

/-- The orbit map of `F_S`, descended to the fppf homogeneous quotient `GL_N / P_w` by the
weight parabolic of a weight `w` cutting out the stabilizer of `F_S`. -/
noncomputable def fppfHomogeneousQuotientToGrassmannian :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) ⟶
      CommAlgCat.pointsSheaf (Over.mk (Grassmannian.toSpec R (Fin N → R) Sᶜ.card)) :=
  (CommHopfAlgCat.fppfHomogeneousQuotientHomEquiv _ _ _).symm
    ⟨grassmannianOrbitPoints R S, fun _ g n ↦ congrArg ULift.up
      ((grassmannianOrbitHom_eq_iff hw _ _).mpr (by simp))⟩

/-- The descended orbit map restricts to the orbit map along the quotient projection. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientToGrassmannian :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) ≫
      (fppfHomogeneousQuotientToGrassmannian R S w hw).hom = grassmannianOrbitPoints R S :=
  CommHopfAlgCat.fppfHomogeneousQuotientHomEquiv_symm_apply _ _ _ _ _

instance isIso_fppfHomogeneousQuotientToGrassmannian :
    IsIso (fppfHomogeneousQuotientToGrassmannian R S w hw) :=
  CommHopfAlgCat.isIso_fppfHomogeneousQuotientHomEquiv_symm _ _ _ _ _ fun _ g g' h ↦
    (grassmannianOrbitHom_eq_iff hw g g').mp (congrArg ULift.down h)

/-- **`GL_N / P` is the Grassmannian.** Over every commutative ring `R`, let `S` be a set of
coordinates and `w` a weight whose weight parabolic `P_w` is the stabilizer of the coordinate
subspace `F_S` spanned by the `e_i` with `i ∈ S`, that is, `w i < w j` exactly when `i ∉ S` and
`j ∈ S`. Then `g ↦ g · F_S` identifies the fppf homogeneous quotient `GL_N / P_w` with the sheaf
of points of the Grassmannian scheme of quotients of rank `#Sᶜ` of `Rᴺ`. -/
noncomputable def fppfHomogeneousQuotientIsoGrassmannian :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) ≅
      CommAlgCat.pointsSheaf (Over.mk (Grassmannian.toSpec R (Fin N → R) Sᶜ.card)) :=
  asIso (fppfHomogeneousQuotientToGrassmannian R S w hw)

@[simp]
theorem fppfHomogeneousQuotientIsoGrassmannian_hom :
    (fppfHomogeneousQuotientIsoGrassmannian R S w hw).hom =
      fppfHomogeneousQuotientToGrassmannian R S w hw :=
  (rfl)

variable {n : ℕ} in
/-- **`GL_(n+1)/P_({a}ᶜ)` is a Grassmannian.** The maximal standard parabolic `P_({a}ᶜ)`, whose
Levi label omits only the simple reflection `a`, is the stabilizer of the coordinate subspace
spanned by `e₀, …, e_a`. So `GL_(n+1)/P_({a}ᶜ)` is the Grassmannian of quotients of `R^(n+1)` of
rank `#(Iic a)ᶜ = n - a`, that is, of the direct summands of rank `a + 1`. -/
noncomputable def fppfHomogeneousQuotientStandardWeightIsoGrassmannian (a : Fin n) :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
        (weightParabolicDefiningHopfIdeal R (standardWeight ({a}ᶜ : Finset (Fin n)))) ≅
      CommAlgCat.pointsSheaf
        (Over.mk (Grassmannian.toSpec R (Fin (n + 1) → R) (Finset.Iic a.castSucc)ᶜ.card)) :=
  fppfHomogeneousQuotientIsoGrassmannian R _ _ (standardWeight_compl_singleton_lt_iff a)

end Quotient

end TauCeti.GeneralLinear
