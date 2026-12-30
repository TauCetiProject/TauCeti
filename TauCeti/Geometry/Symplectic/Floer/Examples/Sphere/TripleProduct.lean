/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere.Hurewicz
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Symplectic.Floer.Examples.DensePeriod
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern.Hurewicz
public import TauCeti.Geometry.Symplectic.Manifold.Rescale
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.FubiniStudySphere
import TauCeti.Geometry.Manifold.Instances.OnePoint.Hurewicz
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Chern
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Support
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern.Prod
import TauCeti.Geometry.Symplectic.Manifold.Prod.Area

/-!
# Pairs of pants in `S² × S² × S²` with dense areas

Let `X = S² × S² × S²`, with the product symplectic form of areas `1`, `√2` and `√3` on the three
factors (`TauCeti.Floer.DensePeriodExample.tripleSphereForm`). The classes of the coordinate spheres
identify `π₂(X)` with `ℤ³`; the class `(a, b, c)` has area `a + √2 b + √3 c` and first Chern number
`2 (a + b + c)`. No nonzero class has both numbers equal to zero, so the period group `Γ` of capped
Floer theory on `X` is `ℤ³` as well
(`TauCeti.Floer.DensePeriodExample.tripleSpherePeriodGroupEquiv`).

On this manifold the energy and the index do not bound the support of a product on Floer homology.
Every nonempty open interval contains the areas of infinitely many classes of `Γ` of a given even
first Chern number
(`TauCeti.Floer.DensePeriodExample.infinite_setOf_chern_eq_and_area_mem_Ioo_tripleSphere`). Hence an
upper bound for the area and the value of `c₁` that the gradings of the orbits prescribe leave
infinitely many classes. The support is finite because the solutions satisfy a compactness theorem:
for nondegenerate Hamiltonians and tame almost complex structures, only finitely many classes of
area less than `L` contain a Floer pair of pants with given orbits
(`TauCeti.Floer.DensePeriodExample.finite_setOf_productClass_eq_and_area_lt_tripleSphere`). So any
count of Floer pairs of pants, class by class, is a series in the Novikov completion of the group
ring of `Γ`, and in particular the number of rigid solutions is
(`TauCeti.Floer.DensePeriodExample.finite_setOf_pairOfPantsCount_ne_zero_and_area_lt_tripleSphere`).

## Main definitions

In the namespace `TauCeti.Floer.DensePeriodExample`:

* `tripleSphereForm`: the symplectic form of areas `1`, `√2` and `√3` on `S² × S² × S²`.
* `tripleSphereClass`: the class in `π₂(S² × S² × S²)` with given degrees on the three factors.
* `tripleSpherePeriodGroupEquiv`: the isomorphism of `ℤ³` with the period group.

## Main results

In the same namespace:

* `tripleSphereClass_bijective`: the coordinate spheres identify `π₂(S² × S² × S²)` with `ℤ³`.
* `infinite_setOf_chern_eq_and_area_mem_Ioo_tripleSphere`: infinitely many classes have first Chern
  number `2 k` and area in a given open interval.
* `finite_setOf_productClass_eq_and_area_lt_tripleSphere`: finitely many classes below every area
  level contain a Floer pair of pants with given orbits.
* `finite_setOf_pairOfPantsCount_ne_zero_and_area_lt_tripleSphere`: finitely many classes below
  every area level have a nonzero count.
* `infinite_setOf_forall_productClass_ne_tripleSphere`: infinitely many classes with first Chern
  number `2 k` and area in a given open interval contain no Floer pair of pants with given orbits.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients of
  Floer homology.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, the chapter on
  Floer homology and Novikov rings.
-/

public section

noncomputable section

open AlgebraicTopology Function HomotopyGroup OnePoint Set TauCeti.ThricePuncturedSphere
open scoped Manifold Topology Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti.Floer.DensePeriodExample

/-- The model with corners of `S² × S² × S²`. -/
local notation "𝓘³" => ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ))

/-- The product of three Riemann spheres. -/
local notation "S²³" => OnePoint ℂ × OnePoint ℂ × OnePoint ℂ

/-- The product symplectic form on `S² × S² × S²` whose factors have areas `1`, `√2` and `√3`: the
Fubini-Study form of the Riemann sphere has area `1`. -/
def tripleSphereForm : SmoothTwoForm 𝓘³ S²³ :=
  fubiniStudyForm.prod ((√2 • fubiniStudyForm).prod (√3 • fubiniStudyForm))

/-- The defining equation of `TauCeti.Floer.DensePeriodExample.tripleSphereForm`. -/
theorem tripleSphereForm_def : tripleSphereForm =
    fubiniStudyForm.prod ((√2 • fubiniStudyForm).prod (√3 • fubiniStudyForm)) :=
  (rfl)

/-- The form of areas `1`, `√2` and `√3` on `S² × S² × S²` is symplectic. -/
theorem isSymplectic_tripleSphereForm : tripleSphereForm.IsSymplectic :=
  isSymplectic_fubiniStudyForm.prod
    ((isSymplectic_fubiniStudyForm.smul _ (Real.sqrt_ne_zero'.2 (by norm_num))).prod
      (isSymplectic_fubiniStudyForm.smul _ (Real.sqrt_ne_zero'.2 (by norm_num))))

/-- The form of areas `1`, `√2` and `√3` on `S² × S² × S²` is continuously differentiable, as its
integration over spheres requires. -/
theorem isSmoothForm_tripleSphereForm : IsSmoothForm 𝓘³ 1 tripleSphereForm.val :=
  tripleSphereForm.isSmoothForm.of_le (by simp)

/-- The form of areas `1`, `√2` and `√3` on `S² × S² × S²` is closed. -/
theorem mextDeriv_tripleSphereForm : mextDeriv (I := 𝓘³) tripleSphereForm.val = 0 :=
  (SmoothForm.isClosed_def _).1 isSymplectic_tripleSphereForm.isClosed

/-- The class of the standard sphere in `π₂(S²)`. -/
local notation "𝔰" => (Additive.ofMul (⟦riemannSphereSquare⟧) : Additive (π_ 2 (OnePoint ℂ) ∞))

/-- The class in `π₂(S² × S² × S²)` with degrees `k.1`, `k.2.1` and `k.2.2`: its coordinates are
these multiples of the class of the standard sphere. -/
def tripleSphereClass : ℤ × ℤ × ℤ →+ Additive (π_ 2 S²³ (∞, ∞, ∞)) where
  toFun k := .ofMul (HomotopyGroup.prod (k.1 • 𝔰).toMul
    (HomotopyGroup.prod (k.2.1 • 𝔰).toMul (k.2.2 • 𝔰).toMul))
  map_zero' := by simp
  map_add' k l := by simp [add_smul, HomotopyGroup.prod_mul]

/-- The defining equation of `TauCeti.Floer.DensePeriodExample.tripleSphereClass`. -/
theorem tripleSphereClass_apply (k : ℤ × ℤ × ℤ) : tripleSphereClass k =
    .ofMul (HomotopyGroup.prod (k.1 • 𝔰).toMul
      (HomotopyGroup.prod (k.2.1 • 𝔰).toMul (k.2.2 • 𝔰).toMul)) :=
  (rfl)

/-- **The coordinate spheres identify `π₂(S² × S² × S²)` with `ℤ³`**: every class is a combination
of the three coordinate spheres, with unique degrees. -/
theorem tripleSphereClass_bijective : Bijective tripleSphereClass := by
  have hinj {m n : ℤ} (h : (m • 𝔰).toMul = (n • 𝔰).toMul) : m = n :=
    bijective_zmultiplesHom_riemannSphereSquare.1 <| by
      rw [zmultiplesHom_apply, zmultiplesHom_apply, Additive.toMul.injective h]
  have hsurj (a : π_ 2 (OnePoint ℂ) ∞) : ∃ k : ℤ, (k • 𝔰).toMul = a := by
    obtain ⟨k, hk⟩ := bijective_zmultiplesHom_riemannSphereSquare.2 (.ofMul a)
    exact ⟨k, by rw [← zmultiplesHom_apply, hk, toMul_ofMul]⟩
  refine ⟨fun k l h ↦ ?_, fun a ↦ ?_⟩
  · -- The degrees are read off from the coordinates of the class.
    rw [tripleSphereClass_apply, tripleSphereClass_apply] at h
    have h' := Additive.ofMul.injective h
    have h₁ := congrArg (HomotopyGroup.map ContinuousMap.fst rfl) h'
    have h₂ := congrArg (HomotopyGroup.map ContinuousMap.snd rfl) h'
    rw [HomotopyGroup.map_fst_prod, HomotopyGroup.map_fst_prod] at h₁
    rw [HomotopyGroup.map_snd_prod, HomotopyGroup.map_snd_prod] at h₂
    have h₃ := congrArg (HomotopyGroup.map ContinuousMap.fst rfl) h₂
    have h₄ := congrArg (HomotopyGroup.map ContinuousMap.snd rfl) h₂
    rw [HomotopyGroup.map_fst_prod, HomotopyGroup.map_fst_prod] at h₃
    rw [HomotopyGroup.map_snd_prod, HomotopyGroup.map_snd_prod] at h₄
    exact Prod.ext (hinj h₁) (Prod.ext (hinj h₃) (hinj h₄))
  · obtain ⟨⟨a₁, a'⟩, ha⟩ := (HomotopyGroup.prodEquiv (N := Fin 2) (∞ : OnePoint ℂ)
      ((∞, ∞) : OnePoint ℂ × OnePoint ℂ)).symm.surjective a.toMul
    obtain ⟨⟨a₂, a₃⟩, rfl⟩ := (HomotopyGroup.prodEquiv (N := Fin 2) (∞ : OnePoint ℂ)
      (∞ : OnePoint ℂ)).symm.surjective a'
    obtain ⟨k₁, rfl⟩ := hsurj a₁
    obtain ⟨k₂, rfl⟩ := hsurj a₂
    obtain ⟨k₃, rfl⟩ := hsurj a₃
    refine ⟨(k₁, k₂, k₃), Additive.toMul.injective ?_⟩
    rw [← ha, tripleSphereClass_apply, toMul_ofMul, HomotopyGroup.prodEquiv_symm_apply,
      HomotopyGroup.prodEquiv_symm_apply]

/-- The area of the class with degrees `(a, b, c)` is `a + √2 b + √3 c`. -/
@[simp]
theorem sphereIntegral_tripleSphereClass (k : ℤ × ℤ × ℤ) :
    sphereIntegral tripleSphereForm.val (∞, ∞, ∞) (tripleSphereClass k).toMul = tripleArea k := by
  -- The class `𝔰` is typed in `Additive (π_ 2 _ _)`; its underlying class is that of the standard
  -- sphere by definition, but `toMul_ofMul` does not rewrite at the type of the quotient.
  have h₁ : sphereIntegral fubiniStudyForm.val ∞ (𝔰).toMul = 1 :=
    sphereIntegral_fubiniStudyForm_riemannSphereSquare
  have h (n : ℤ) : sphereIntegral fubiniStudyForm.val ∞ (n • 𝔰).toMul = n := by
    rw [← sphereIntegralHom_apply isSmoothForm_fubiniStudyForm mextDeriv_fubiniStudyForm,
      map_zsmul, sphereIntegralHom_apply, h₁, zsmul_one]
  have hc := isSymplectic_fubiniStudyForm.isClosed
  rw [tripleSphereClass_apply, toMul_ofMul]
  simp only [tripleSphereForm_def]
  rw [sphereIntegral_prod hc (SmoothTwoForm.isClosed_prod (hc.smul _) (hc.smul _)),
    sphereIntegral_prod (hc.smul _) (hc.smul _)]
  simp only [SetLike.val_smul, sphereIntegral_smul, h, tripleArea_apply, smul_eq_mul, add_assoc]

/-- The first Chern number of the class with degrees `(a, b, c)` is `2 a + 2 b + 2 c`. -/
@[simp]
theorem firstChernHom_tripleSphereClass (k : ℤ × ℤ × ℤ) :
    isSymplectic_tripleSphereForm.isNondegenerate.firstChernHom (∞, ∞, ∞)
      (tripleSphereClass k) = chernTripleSphereProduct k := by
  have h {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)} (hσ : σ.IsNondegenerate)
      (hJ : σ.Tames (.ofComplexManifold ℂ (OnePoint ℂ))) (n : ℤ) :
      hσ.firstChernHom ∞ (n • 𝔰) = 2 * n := by
    rw [map_zsmul, hσ.firstChernHom_apply_mk_riemannSphereSquare hJ, smul_eq_mul,
      mul_comm]
  have hn := isSymplectic_fubiniStudyForm.isNondegenerate
  have hJ := compatible_fubiniStudyForm.tames
  have h2 : 0 < √2 := by positivity
  have h3 : 0 < √3 := by positivity
  rw [tripleSphereClass_apply]
  -- `tripleSphereForm` is this product by definition. It cannot be rewritten to the product,
  -- because the proof of nondegeneracy in the goal depends on the form.
  refine (hn.firstChernHom_prod_apply ((hn.smul _ h2.ne').prod (hn.smul _ h3.ne')) _ _ _ _).trans ?_
  rw [(hn.smul _ h2.ne').firstChernHom_prod_apply (hn.smul _ h3.ne'), ofMul_toMul,
    ofMul_toMul, ofMul_toMul, h _ hJ, h _ (hJ.smul h2),
    h _ (hJ.smul h3), chernTripleSphereProduct_apply, add_assoc]

/-- The area on `H₂(S² × S² × S²; ℤ)`. -/
local notation "ω³" =>
  homologySphereIntegralHom isSmoothForm_tripleSphereForm mextDeriv_tripleSphereForm

/-- The first Chern number on `H₂(S² × S² × S²; ℤ)`. -/
local notation "c₁³" => isSymplectic_tripleSphereForm.isNondegenerate.homologyFirstChernHom

/-- The area of the image of `(a, b, c)` in the period group is `a + √2 b + √3 c`. -/
private theorem area_ofHomotopyGroup_tripleSphereClass (k : ℤ × ℤ × ℤ) :
    PeriodGroup.area _ _
      (SphericalPeriodGroup.ofHomotopyGroup ω³ c₁³ (∞, ∞, ∞) (tripleSphereClass k)) =
      tripleArea k := by
  rw [SphericalPeriodGroup.area_ofHomotopyGroup, homologySphereIntegralHom_hurewiczIntHom,
    sphereIntegralHom_apply, sphereIntegral_tripleSphereClass]

/-- The first Chern number of the image of `(a, b, c)` in the period group is `2 a + 2 b + 2 c`. -/
private theorem chern_ofHomotopyGroup_tripleSphereClass (k : ℤ × ℤ × ℤ) :
    PeriodGroup.chern _ _
      (SphericalPeriodGroup.ofHomotopyGroup ω³ c₁³ (∞, ∞, ∞) (tripleSphereClass k)) =
      chernTripleSphereProduct k := by
  rw [SphericalPeriodGroup.chern_ofHomotopyGroup,
    SmoothTwoForm.IsNondegenerate.homologyFirstChernHom_hurewiczIntHom,
    firstChernHom_tripleSphereClass]

/-- Classes of different degrees are different in the period group: their areas or their first Chern
numbers differ. -/
private theorem injective_ofHomotopyGroup_tripleSphereClass : Injective
    ((SphericalPeriodGroup.ofHomotopyGroup ω³ c₁³ (∞, ∞, ∞)).comp tripleSphereClass) := by
  refine (injective_iff_map_eq_zero _).2 fun k hk ↦ ?_
  rw [AddMonoidHom.comp_apply] at hk
  rw [← AddSubgroup.mem_bot, ← ker_tripleArea_prod_chernTripleSphereProduct,
    AddMonoidHom.mem_ker, AddMonoidHom.prod_apply, ← area_ofHomotopyGroup_tripleSphereClass,
    ← chern_ofHomotopyGroup_tripleSphereClass, hk, map_zero, map_zero, Prod.mk_zero_zero]

/-- **The period group of `S² × S² × S²` with areas `1`, `√2` and `√3` is `ℤ³`**: the class with
degrees `(a, b, c)` is determined by its area `a + √2 b + √3 c` and its first Chern number
`2 a + 2 b + 2 c`. -/
def tripleSpherePeriodGroupEquiv : ℤ × ℤ × ℤ ≃+ SphericalPeriodGroup ω³ c₁³ :=
  .ofBijective ((SphericalPeriodGroup.ofHomotopyGroup ω³ c₁³ (∞, ∞, ∞)).comp tripleSphereClass)
    ⟨injective_ofHomotopyGroup_tripleSphereClass,
      (SphericalPeriodGroup.ofHomotopyGroup_surjective _).comp tripleSphereClass_bijective.2⟩

/-- The defining equation of `TauCeti.Floer.DensePeriodExample.tripleSpherePeriodGroupEquiv`. -/
theorem tripleSpherePeriodGroupEquiv_apply (k : ℤ × ℤ × ℤ) : tripleSpherePeriodGroupEquiv k =
    SphericalPeriodGroup.ofHomotopyGroup ω³ c₁³ (∞, ∞, ∞) (tripleSphereClass k) :=
  (rfl)

/-- The area on the period group of `S² × S² × S²`, in the coordinates `ℤ³`. -/
@[simp]
theorem area_tripleSpherePeriodGroupEquiv (k : ℤ × ℤ × ℤ) :
    PeriodGroup.area _ _ (tripleSpherePeriodGroupEquiv k) = tripleArea k :=
  area_ofHomotopyGroup_tripleSphereClass k

/-- The first Chern number on the period group of `S² × S² × S²`, in the coordinates `ℤ³`. -/
@[simp]
theorem chern_tripleSpherePeriodGroupEquiv (k : ℤ × ℤ × ℤ) :
    PeriodGroup.chern _ _ (tripleSpherePeriodGroupEquiv k) = chernTripleSphereProduct k :=
  chern_ofHomotopyGroup_tripleSphereClass k

/-- **The areas are dense on every level of the first Chern number.** In the period group of
`S² × S² × S²` with areas `1`, `√2` and `√3`, infinitely many classes have first Chern number `2 k`
and area in a given nonempty open interval. So a bound for the area and the value of the first Chern
number do not leave finitely many classes. -/
theorem infinite_setOf_chern_eq_and_area_mem_Ioo_tripleSphere (k : ℤ) {r s : ℝ} (hrs : r < s) :
    {A : SphericalPeriodGroup ω³ c₁³ | PeriodGroup.chern _ _ A = 2 * k ∧
      PeriodGroup.area _ _ A ∈ Ioo r s}.Infinite := by
  -- Classes of the model `ℤ × ℤ × ℤ` with these periods, carried over by the isomorphism.
  refine Infinite.mono ?_ (((infinite_setOf_chern_eq_and_area_mem_Ioo_tripleSphereProduct k
    hrs).preimage fun γ _ ↦ QuotientAddGroup.mk_surjective γ).image
      tripleSpherePeriodGroupEquiv.injective.injOn)
  rintro _ ⟨n, hn, rfl⟩
  simpa [PeriodGroup.chern_mk, PeriodGroup.area_mk] using hn

/-! ### The classes of Floer pairs of pants

The hypotheses on `K`, `H` and `J` are those of
`TauCeti.SmoothTwoForm.finite_setOf_productClass_eq_and_area_lt`: smooth Floer data on the pair of
pants, equal beyond the height `T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`, with `J` tamed by
the symplectic form and nondegenerate one-periodic orbits of the `H_q`. -/

section Support

variable {K : ℂ → S²³ → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → S²³ → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : S²³) → AlmostComplexStructure (TangentSpace 𝓘³ x)}
  {Jq : Puncture → ℝ → (x : S²³) → AlmostComplexStructure (TangentSpace 𝓘³ x)}
  {x : ∀ q, contractiblePeriodicSolutions
    (fun t ↦ tripleSphereForm.hamiltonianVectorField (H q t)) 1}
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : S²³) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘³) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘³) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt 𝓘³ α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt 𝓘³ α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (isSymplectic_tripleSphereForm.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
  (hnd : ∀ q, ∀ y ∈ periodicSolutions
      (fun t ↦ tripleSphereForm.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt 𝓘³
      (timeDependentFlowOf (fun t ↦ tripleSphereForm.hamiltonianVectorField (H q t)) 0 1) (y 0))

include hK hKH hH hHs hJ hJt hJe hnd

/-- **Finitely many classes below every area level contain a Floer pair of pants**, in
`S² × S² × S²` with areas `1`, `√2` and `√3`, for given contractible orbits `x_q` with cap classes
`κ_q`. By `infinite_setOf_chern_eq_and_area_mem_Ioo_tripleSphere` this does not follow from the
energy and the index. -/
theorem finite_setOf_productClass_eq_and_area_lt_tripleSphere
    (κ : ∀ q, OrbitCapClass ω³ c₁³ (x q)) (L : ℝ) :
    {A : SphericalPeriodGroup ω³ c₁³ | (∃ (u : ℝ × ℝ → S²³)
      (hu : SmoothTwoForm.IsFloerPairOfPants tripleSphereForm K J
        (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.productClass κ = A) ∧ PeriodGroup.area _ _ A < L}.Finite :=
  SmoothTwoForm.finite_setOf_productClass_eq_and_area_lt hK hKH hH hHs hJ hJe hnd
    isSymplectic_tripleSphereForm hJt (homologySphereIntegralHom_hurewiczIntHom _ _) κ L

/-- **The number of rigid Floer pairs of pants has finite support below every area level**, in
`S² × S² × S²` with areas `1`, `√2` and `√3`: for given contractible orbits `x_q` with cap classes
`κ_q`, only finitely many classes of area less than `L` have a nonzero count. -/
theorem finite_setOf_pairOfPantsCount_ne_zero_and_area_lt_tripleSphere
    (κ : ∀ q, OrbitCapClass ω³ c₁³ (x q)) (L : ℝ) :
    {A | SmoothTwoForm.pairOfPantsCount isSymplectic_tripleSphereForm
      (SmoothTwoForm.IsNondegenerate.homologyFirstChernHom_hurewiczIntHom _) hHs K J κ A ≠ 0 ∧
        PeriodGroup.area _ _ A < L}.Finite :=
  SmoothTwoForm.finite_setOf_pairOfPantsCount_ne_zero_and_area_lt _
    (homologySphereIntegralHom_hurewiczIntHom _ _) _ hK hKH hH hHs hJ hJt hJe hnd κ L

/-- **Infinitely many classes contain no Floer pair of pants**, in `S² × S² × S²` with areas `1`,
`√2` and `√3`, for given contractible orbits `x_q` with cap classes `κ_q`. These classes can be
chosen with first Chern number `2 k` and area in a given nonempty open interval, for every `k`, so
the index and a bound for the energy do not exclude them. -/
theorem infinite_setOf_forall_productClass_ne_tripleSphere
    (κ : ∀ q, OrbitCapClass ω³ c₁³ (x q)) (k : ℤ) {r s : ℝ} (hrs : r < s) :
    {A : SphericalPeriodGroup ω³ c₁³ | (PeriodGroup.chern _ _ A = 2 * k ∧
      PeriodGroup.area _ _ A ∈ Ioo r s) ∧ ∀ (u : ℝ × ℝ → S²³)
        (hu : SmoothTwoForm.IsFloerPairOfPants tripleSphereForm K J
          (fun q t ↦ (x q).val (q.endSign * t)) u), hu.productClass κ ≠ A}.Infinite := by
  refine ((infinite_setOf_chern_eq_and_area_mem_Ioo_tripleSphere k hrs).sdiff
    (finite_setOf_productClass_eq_and_area_lt_tripleSphere hK hKH hH hHs hJ hJt hJe hnd κ
      s)).mono ?_
  rintro A ⟨hA, hA'⟩
  exact ⟨hA, fun u hu h ↦ hA' ⟨⟨u, hu, h⟩, hA.2.2⟩⟩

end Support

end TauCeti.Floer.DensePeriodExample
