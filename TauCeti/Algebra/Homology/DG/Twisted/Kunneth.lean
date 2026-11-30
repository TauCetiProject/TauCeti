/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.TrivialAction
public import TauCeti.Algebra.Homology.ModuleCat.Tensor
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic

/-!
# The Künneth theorem for twisted complexes with coefficients acted on trivially

Let `m` be a twisting cocycle on a finite graded set `(P, ind)` over a differential graded algebra
`A` with an augmentation `ε : A → R`, and let `(M, dM)` be a DG right module over `A` on which `A`
acts **trivially**, through the augmentation: `α · a = ε(a) α`. Then the twisted differential

`D (α ⊗ x) = dM α ⊗ x + (-1) ^ |α| Σ_y ε(m x y) α ⊗ y`

only involves the augmented cocycle `ε ∘ m`
(`TauCeti.TwistingCocycle.twistedCochainComplexTrivialActionIso`), and it is the differential of a
tensor product of complexes. This file makes that precise and
deduces the Künneth formula for the cohomology of the twisted complex over a field.

* **The free complex of a cocycle over the ground ring.** A twisting cocycle `c` over the ground
  ring `R`, trivially graded with zero differential, such as `ε ∘ m`
  (`TauCeti.TwistingCocycle.map`), has entries only between generators of consecutive index
  (`TauCeti.TwistingCocycle.m_eq_zero_of_ne_add_one`), and its twisting equation says
  `Σ_y c x y * c y z = 0` (`TauCeti.TwistingCocycle.sum_m_mul_m_eq_zero`). So the module `P → R`,
  graded by `-ind`, with the differential `(D g) y = Σ_x c x y * g x`, is a cochain complex of
  free `R`-modules (`TauCeti.TwistingCocycle.freeComplex`): the twisted complex `R ⊗ ⟨P⟩` with
  coefficients in the ground ring.
* **The twisted complex is a tensor product.** With coefficients acted on trivially, the twisted
  complex `M ⊗ ⟨P⟩` of `m` is isomorphic to the tensor product of the complex `M` with the free
  complex of `ε ∘ m` (`TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`), through
  `α ⊗ g ↦ (x ↦ g x • α)`. The Koszul sign `(-1) ^ |α|` of the twisted differential is the sign
  `(-1) ^ p` of the differential of the tensor product.
* **The Künneth formula.** Over a field `k`, every complex is homotopy equivalent to its cohomology,
  so the Künneth map is an isomorphism
  (`HomologicalComplex.isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi`), and
  `Hⁿ(M ⊗ ⟨P⟩) ≅ ⨁_{p + q = n} Hᵖ(M) ⊗ H^q(k ⊗ ⟨P⟩)`
  (`TauCeti.TwistingCocycle.twistedCochainComplexHomologyKunnethIso`).

For the Barraud–Cornea cocycle of a Morse function and the DG local system of a trivial
fibration `Y × F → Y`, on which the loops act trivially, this is the Künneth formula for DG Morse
homology: `H(Y; C_*(F)) ≅ H(C_*(F)) ⊗ H(k ⊗ ⟨Crit f⟩)`, the second factor being the Morse
complex of the augmented counts of trajectories
(`TauCeti.Geometry.Manifold.Morse.DG.TrivialFibration`).

## Main definitions

* `TauCeti.TwistingCocycle.freeComplex`: the free complex `R ⊗ ⟨P⟩` of a twisting cocycle over the
  ground ring.
* `TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`: with coefficients acted on trivially,
  the tensor product of the coefficients with the free complex of `ε ∘ m` is the twisted complex.
* `TauCeti.TwistingCocycle.twistedCochainComplexHomologyKunnethIso`: the Künneth isomorphism
  `⨁_{p + q = n} Hᵖ(M) ⊗ H^q(k ⊗ ⟨P⟩) ≅ Hⁿ(M ⊗ ⟨P⟩)` over a field.

## Main results

* `TauCeti.TwistingCocycle.sum_m_mul_m_eq_zero`: the twisting equation over the ground ring.
* `twistedCochainComplexXEquiv_twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul`, in the
  namespace `TauCeti.TwistingCocycle`: the isomorphism sends `α ⊗ g` to `x ↦ g x • α`.
* `TauCeti.TwistingCocycle.ι_twistedCochainComplexHomologyKunnethIso_hom`: on each summand the
  Künneth isomorphism is the homology cross product.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 7.
* C. Weibel, *An Introduction to Homological Algebra*, Section 3.6, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex MulOpposite
open scoped TensorProduct

namespace TauCeti

universe u uA uR uP

namespace TwistingCocycle

section Free

variable {R : Type uR} [CommRing R] {P : Type uP} [Fintype P] {ind : P → ℤ}
  (c : TwistingCocycle (trivialGrading R R) (0 : R →ₗ[R] R) P ind)

/-- An entry of a twisting cocycle over the ground ring vanishes unless the indices differ by one:
it has degree `ind y - ind x + 1` for the grading concentrated in degree zero. -/
theorem m_eq_zero_of_ne_add_one {x y : P} (hxy : ind x ≠ ind y + 1) : c.m x y = 0 :=
  ((mem_trivialGrading_iff R R).mp (c.mem_graded x y)).resolve_left (by omega)

/-- **The twisting equation over the ground ring**: the products of consecutive entries of a
twisting cocycle over the ground ring sum to zero. -/
theorem sum_m_mul_m_eq_zero (x z : P) : ∑ y, c.m x y * c.m y z = 0 := by
  have h := c.twisting x z
  rw [LinearMap.zero_apply, eq_comm] at h
  rw [← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : ind x = ind y + 1
  · rw [show ind x - ind y = 1 by omega, Int.negOnePow_one, Units.neg_smul, one_smul]
  · rw [c.m_eq_zero_of_ne_add_one hxy, zero_mul, smul_zero, neg_zero]

/-- The differential of the free complex of a twisting cocycle over the ground ring,
`(D g) y = Σ_x m x y * g x`. -/
def freeDifferential : (P → R) →ₗ[R] (P → R) where
  toFun g y := ∑ x, c.m x y * g x
  map_add' g g' := funext fun y ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r g := funext fun y ↦ by simp [Finset.mul_sum, mul_left_comm]

@[simp]
theorem freeDifferential_apply (g : P → R) (y : P) :
    c.freeDifferential g y = ∑ x, c.m x y * g x :=
  (rfl)

/-- The free differential raises the total degree by one. -/
theorem freeDifferential_mem {n : ℤ} {g : P → R}
    (hg : g ∈ twistedTotalGrading (trivialGrading R R) ind n) :
    c.freeDifferential g ∈ twistedTotalGrading (trivialGrading R R) ind (n + 1) := by
  rw [mem_twistedTotalGrading_iff] at hg ⊢
  intro y
  rw [freeDifferential_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have := SetLike.mul_mem_graded (c.mem_graded x y) (hg x)
  convert this using 2
  ring

/-- The free differential squares to zero, by the twisting equation over the ground ring. -/
theorem freeDifferential_freeDifferential (g : P → R) :
    c.freeDifferential (c.freeDifferential g) = 0 := by
  funext z
  simp only [freeDifferential_apply, Finset.mul_sum, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  calc ∑ y, c.m y z * (c.m x y * g x) = (∑ y, c.m x y * c.m y z) * g x := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = 0 := by rw [c.sum_m_mul_m_eq_zero x z, zero_mul]

/-- The **free complex** of a twisting cocycle over the ground ring: the module `P → R` graded by
`-ind`, with the differential `(D g) y = Σ_x m x y * g x`. -/
def freeComplex : CochainComplex (ModuleCat.{max uR uP} R) ℤ :=
  gradedCochainComplex (twistedTotalGrading (trivialGrading R R) ind) c.freeDifferential
    (LinearMap.isHomogeneous_def.mpr fun _ _ hg ↦ c.freeDifferential_mem hg)
    fun _ g ↦ c.freeDifferential_freeDifferential g

/-- The degree-`n` term of the free complex is the module of functions `P → R` supported on the
generators of index `-n`. -/
def freeComplexXEquiv (n : ℤ) :
    c.freeComplex.X n ≃ₗ[R] twistedTotalGrading (trivialGrading R R) ind n :=
  gradedCochainComplexXEquiv n

/-- Under `freeComplexXEquiv`, the differential of the free complex is `freeDifferential`. -/
theorem freeComplexXEquiv_d {n n' : ℤ} (hn : n + 1 = n') (g : c.freeComplex.X n) :
    (c.freeComplexXEquiv n' ((c.freeComplex.d n n').hom g) : P → R) =
      c.freeDifferential (c.freeComplexXEquiv n g) :=
  gradedCochainComplexXEquiv_d_of_add_one_eq hn g

end Free

section TensorComparison

variable {R : Type u} [CommRing R] {A : Type uA} [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {P : Type u} [Fintype P] {ind : P → ℤ}
  {M : Type u} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM)
  (m : TwistingCocycle 𝒜 d P ind) (e : DGAlgAugmentation h)

/-- The underlying cochain complex of the coefficients. -/
local notation "𝒦" => gradedCochainComplex ℳ dM (IsDGRightModule.isHomogeneous hM)
  (fun _ x ↦ IsDGRightModule.sq_zero hM x)

/-- The free complex of the augmented cocycle. -/
local notation "𝒞" => freeComplex (map e m)

/-- The twisted complex. -/
local notation "𝒯" => twistedCochainComplex m dM hM

omit [GradedAlgebra 𝒜] [Fintype P] [DirectSum.Decomposition ℳ] in
/-- The function `x ↦ g x • α` has total degree `p + q` when `α` has degree `p` and `g` is
supported on the generators of index `-q`. -/
private theorem smul_mem_twistedTotalGrading {p q n : ℤ} (hpq : p + q = n) {α : M}
    (hα : α ∈ ℳ p) {g : P → R} (hg : g ∈ twistedTotalGrading (trivialGrading R R) ind q) :
    (fun x ↦ g x • α) ∈ twistedTotalGrading ℳ ind n := by
  rw [mem_twistedTotalGrading_iff] at hg ⊢
  intro x
  rcases (mem_trivialGrading_iff R R).mp (hg x) with hx | hx
  · rw [show n + ind x = p by omega]
    exact Submodule.smul_mem _ _ hα
  · rw [hx, zero_smul]
    exact Submodule.zero_mem _

/-- The comparison on the summand `𝒦^p ⊗ 𝒞^q`: `α ⊗ g ↦ (x ↦ g x • α)`. -/
private def toTwistedLinear (p q n : ℤ) (hpq : p + q = n) :
    ((𝒦).X p ⊗[R] (𝒞).X q) →ₗ[R] (𝒯).X n :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun α g ↦ (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).symm
      ⟨fun x ↦ ((m.map e).freeComplexXEquiv q g : P → R) x • (gradedCochainComplexXEquiv p α : M),
        smul_mem_twistedTotalGrading hpq (gradedCochainComplexXEquiv p α).property
          ((m.map e).freeComplexXEquiv q g).property⟩)
    (fun α α' g ↦ by
      rw [← map_add]
      congr 1
      ext x
      simp [smul_add])
    (fun r α g ↦ by
      rw [← map_smul]
      congr 1
      ext x
      simp [smul_comm r])
    (fun α g g' ↦ by
      rw [← map_add]
      congr 1
      ext x
      simp [add_smul])
    (fun r α g ↦ by
      rw [← map_smul]
      congr 1
      ext x
      simp [mul_smul])

private theorem twistedCochainComplexXEquiv_toTwistedLinear_tmul {p q n : ℤ} (hpq : p + q = n)
    (α : (𝒦).X p) (g : (𝒞).X q) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n
        (toTwistedLinear hM m e p q n hpq (α ⊗ₜ g)) : P → M) =
      fun x ↦
        ((m.map e).freeComplexXEquiv q g : P → R) x • (gradedCochainComplexXEquiv p α : M) := by
  simp [toTwistedLinear]

/-- The comparison in degree `n`, from the tensor product complex to the twisted complex. -/
private def toTwisted (n : ℤ) : (HomologicalComplex.tensorObj (𝒦) (𝒞)).X n ⟶ (𝒯).X n :=
  mapBifunctorDesc fun p q hpq ↦ ModuleCat.ofHom (toTwistedLinear hM m e p q n hpq)

private theorem toTwisted_ιTensorObj_apply {p q n : ℤ} (hpq : p + q = n) (α : (𝒦).X p)
    (g : (𝒞).X q) :
    (toTwisted hM m e n).hom ((ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g)) =
      toTwistedLinear hM m e p q n hpq (α ⊗ₜ g) :=
  congr($(ι_mapBifunctorDesc (K₁ := 𝒦) (K₂ := 𝒞) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
    (fun p q h ↦ ModuleCat.ofHom (toTwistedLinear hM m e p q n h)) p q hpq).hom (α ⊗ₜ g))

/-- Morphisms out of the tensor product complex in degree `n` agree once they agree on the pure
tensors of every summand. -/
private theorem tensor_hom_ext {n : ℤ} {Z : ModuleCat.{u} R}
    {φ ψ : (HomologicalComplex.tensorObj (𝒦) (𝒞)).X n ⟶ Z}
    (hφψ : ∀ (p q : ℤ) (hpq : p + q = n) (α : (𝒦).X p) (g : (𝒞).X q),
      φ.hom ((ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g)) =
        ψ.hom ((ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g))) :
    φ = ψ :=
  mapBifunctor.hom_ext fun p q hpq ↦ ModuleCat.hom_ext <| TensorProduct.ext' fun α g ↦
    hφψ p q hpq α g

/-- The summand inclusions of the tensor product complex agree on `α ⊗ g` whatever the names of
the degrees, once the underlying elements agree. -/
private theorem ιTensorObj_tmul_congr {p q p' q' n : ℤ} (hp : p' = p) (hq : q' = q)
    (hpq : p + q = n) (hpq' : p' + q' = n) (α : (𝒦).X p) (α' : (𝒦).X p') (g : (𝒞).X q)
    (g' : (𝒞).X q') (hα : (gradedCochainComplexXEquiv p' α' : M) = gradedCochainComplexXEquiv p α)
    (hg : ((map e m).freeComplexXEquiv q' g' : P → R) = (map e m).freeComplexXEquiv q g) :
    (ιTensorObj (𝒦) (𝒞) p' q' n hpq').hom (α' ⊗ₜ g') =
      (ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g) := by
  subst hp hq
  obtain rfl := (gradedCochainComplexXEquiv p').injective (Subtype.ext hα)
  obtain rfl := ((map e m).freeComplexXEquiv q').injective (Subtype.ext hg)
  rfl

open scoped Classical in
/-- The basis element of the free complex at a generator `x`, in degree `-ind x`. -/
private def freeBasis (x : P) : (𝒞).X (-ind x) :=
  ((map e m).freeComplexXEquiv (-ind x)).symm
    ⟨Pi.single x 1, (mem_twistedTotalGrading_iff).mpr fun y ↦ by
      rcases eq_or_ne y x with rfl | hy
      · simp
      · simp [Pi.single_eq_of_ne hy]⟩

open scoped Classical in
private theorem freeComplexXEquiv_freeBasis (x : P) :
    ((map e m).freeComplexXEquiv (-ind x) (freeBasis m e x) : P → R) = Pi.single x 1 := by
  simp [freeBasis]

/-- The coefficient of a generator `x` in a twisted chain of total degree `n`, an element of
degree `n + ind x` of the coefficients. -/
private def twistedCoeff (n : ℤ) (x : P) : (𝒯).X n →ₗ[R] (𝒦).X (n + ind x) where
  toFun f := (gradedCochainComplexXEquiv (n + ind x)).symm
    ⟨(twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f : P → M) x,
      (mem_twistedTotalGrading_iff.mp
        (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f).property) x⟩
  map_add' f f' := by
    rw [← map_add]
    congr 1
    ext
    simp
  map_smul' r f := by
    rw [← map_smul]
    congr 1
    ext
    simp

private theorem gradedCochainComplexXEquiv_twistedCoeff (n : ℤ) (x : P) (f : (𝒯).X n) :
    (gradedCochainComplexXEquiv (n + ind x) (twistedCoeff hM m n x f) : M) =
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f : P → M) x := by
  simp [twistedCoeff]

/-- The comparison in degree `n`, from the twisted complex to the tensor product complex:
`f ↦ Σ_x f x ⊗ x`. -/
private def fromTwisted (n : ℤ) : (𝒯).X n ⟶ (HomologicalComplex.tensorObj (𝒦) (𝒞)).X n :=
  ModuleCat.ofHom
    { toFun f := ∑ x, (ιTensorObj (𝒦) (𝒞) (n + ind x) (-ind x) n (by ring)).hom
        (twistedCoeff hM m n x f ⊗ₜ freeBasis m e x)
      map_add' f f' := by
        simp only [map_add, TensorProduct.add_tmul]
        exact Finset.sum_add_distrib
      map_smul' r f := by
        simp only [map_smul, ← TensorProduct.smul_tmul', RingHom.id_apply]
        exact Finset.smul_sum.symm }

private theorem fromTwisted_apply (n : ℤ) (f : (𝒯).X n) :
    (fromTwisted hM m e n).hom f = ∑ x, (ιTensorObj (𝒦) (𝒞) (n + ind x) (-ind x) n (by ring)).hom
      (twistedCoeff hM m n x f ⊗ₜ freeBasis m e x) :=
  (rfl)

open scoped Classical in
/-- The component of an element `g` of degree `q` of the free complex at a generator `x`. -/
private def freeComponent {q : ℤ} (g : (𝒞).X q) (x : P) : (𝒞).X q :=
  ((map e m).freeComplexXEquiv q).symm
    ⟨Pi.single x (((map e m).freeComplexXEquiv q g : P → R) x),
      (mem_twistedTotalGrading_iff).mpr fun y ↦ by
        rcases eq_or_ne y x with rfl | hy
        · rw [Pi.single_eq_same]
          exact (mem_twistedTotalGrading_iff.mp ((map e m).freeComplexXEquiv q g).property) y
        · rw [Pi.single_eq_of_ne hy]
          exact Submodule.zero_mem _⟩

open scoped Classical in
private theorem sum_freeComponent {q : ℤ} (g : (𝒞).X q) : ∑ x, freeComponent m e g x = g := by
  apply ((map e m).freeComplexXEquiv q).injective
  ext y
  simp [freeComponent, Finset.sum_apply, Pi.single_apply]

/-- **The comparison from the tensor product complex is undone by the comparison back**, on a pure
tensor `α ⊗ g` of a summand. -/
private theorem fromTwisted_toTwistedLinear_tmul {p q n : ℤ} (hpq : p + q = n) (α : (𝒦).X p)
    (g : (𝒞).X q) :
    (fromTwisted hM m e n).hom (toTwistedLinear hM m e p q n hpq (α ⊗ₜ g)) =
      (ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g) := by
  rw [fromTwisted_apply]
  conv_rhs => rw [← sum_freeComponent m e g, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set gx := ((map e m).freeComplexXEquiv q g : P → R) x with hgx
  have hcoeff : (gradedCochainComplexXEquiv (n + ind x)
      (twistedCoeff hM m n x (toTwistedLinear hM m e p q n hpq (α ⊗ₜ g))) : M) =
        gx • (gradedCochainComplexXEquiv p α : M) := by
    rw [gradedCochainComplexXEquiv_twistedCoeff,
      twistedCochainComplexXEquiv_toTwistedLinear_tmul]
  by_cases hx : gx = 0
  · -- both terms vanish
    have h₁ : twistedCoeff hM m n x (toTwistedLinear hM m e p q n hpq (α ⊗ₜ g)) = 0 :=
      (gradedCochainComplexXEquiv (n + ind x)).injective (Subtype.ext (by simp [hcoeff, hx]))
    have h₂ : freeComponent m e g x = 0 :=
      ((map e m).freeComplexXEquiv q).injective (Subtype.ext (by simp [freeComponent, ← hgx, hx]))
    rw [h₁, h₂, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero]
  · -- the generator `x` has index `-q`, so both terms lie in the summand of bidegree `(p, q)`
    have hq : q + ind x = 0 := ((mem_trivialGrading_iff R R).mp
      ((mem_twistedTotalGrading_iff.mp ((map e m).freeComplexXEquiv q g).property) x)).resolve_right
        hx
    have hp : n + ind x = p := by omega
    have hα : (gradedCochainComplexXEquiv p α : M) ∈ ℳ (n + ind x) := by
      rw [hp]
      exact (gradedCochainComplexXEquiv p α).property
    have h₁ : twistedCoeff hM m n x (toTwistedLinear hM m e p q n hpq (α ⊗ₜ g)) =
        gx • (gradedCochainComplexXEquiv (n + ind x)).symm ⟨_, hα⟩ :=
      (gradedCochainComplexXEquiv (n + ind x)).injective (Subtype.ext (by simp [hcoeff]))
    rw [h₁, TensorProduct.smul_tmul]
    refine ιTensorObj_tmul_congr hM m e hp (by omega) hpq _ _ _ _ _ (by simp) ?_
    ext y
    simp [freeBasis, freeComponent, ← hgx, Pi.single_apply]

/-- **The comparison back to the tensor product complex is undone by the comparison from it.** -/
private theorem toTwisted_fromTwisted (n : ℤ) (f : (𝒯).X n) :
    (toTwisted hM m e n).hom ((fromTwisted hM m e n).hom f) = f := by
  apply (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).injective
  ext y
  rw [fromTwisted_apply, map_sum, map_sum, Submodule.coe_sum, Finset.sum_apply]
  simp_rw [toTwisted_ιTensorObj_apply, twistedCochainComplexXEquiv_toTwistedLinear_tmul,
    gradedCochainComplexXEquiv_twistedCoeff, freeComplexXEquiv_freeBasis]
  classical
  rw [Finset.sum_eq_single y (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
  simp

/-- The comparison between the tensor product complex and the twisted complex in degree `n`. -/
private def degreeIso (n : ℤ) : (HomologicalComplex.tensorObj (𝒦) (𝒞)).X n ≅ (𝒯).X n where
  hom := toTwisted hM m e n
  inv := fromTwisted hM m e n
  hom_inv_id := tensor_hom_ext hM m e fun p q hpq α g ↦ by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, toTwisted_ιTensorObj_apply,
      fromTwisted_toTwistedLinear_tmul, ModuleCat.hom_id, LinearMap.id_apply]
  inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun f ↦ by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, toTwisted_fromTwisted, ModuleCat.hom_id,
      LinearMap.id_apply]

variable {m e} in
/-- **The comparison commutes with the differentials**: on `α ⊗ g`, both composites give
`x ↦ g x • dM α + (-1) ^ p Σ_y ε(m y x) g y • α`. -/
private theorem toTwisted_comm (hε : ∀ (a : A) (α : M), op a • α = e a • α) (i : ℤ) :
    toTwisted hM m e i ≫ (𝒯).d i (i + 1) =
      (HomologicalComplex.tensorObj (𝒦) (𝒞)).d i (i + 1) ≫ toTwisted hM m e (i + 1) := by
  refine tensor_hom_ext hM m e fun p q hpq α g ↦ ?_
  apply (twistedCochainComplexXEquiv m.mem_graded m.twisting hM (i + 1)).injective
  ext y
  have hα := (gradedCochainComplexXEquiv p α).property
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    toTwisted_ιTensorObj_apply, twistedCochainComplexXEquiv_d,
    d_ιTensorObj_tmul _ _ hpq rfl rfl (by omega) (by omega), map_add, map_zsmul_unit,
    toTwisted_ιTensorObj_apply, toTwisted_ιTensorObj_apply, map_add, map_zsmul_unit,
    twistedCochainComplexXEquiv_toTwistedLinear_tmul]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
    twistedCochainComplexXEquiv_toTwistedLinear_tmul, twistedDifferential_apply,
    gradedCochainComplexXEquiv_d_of_add_one_eq rfl, freeComplexXEquiv_d _ rfl,
    freeDifferential_apply, map_m, ComplexShape.ε_up_ℤ, map_smul, hε,
    koszulTwist_one_eq_negOnePow_smul (Submodule.smul_mem _ _ hα), Finset.sum_smul,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_comm, mul_smul]

/-- **With coefficients acted on trivially, the twisted complex is a tensor product**: if every
`a` acts on `M` through its augmentation, `α · a = ε(a) α`, the twisted complex `M ⊗ ⟨P⟩` of `m`
is the tensor product of the complex `M` with the free complex of the augmented cocycle `ε ∘ m`.
On a summand `M^p ⊗ (P → R)^q` it sends `α ⊗ g` to `x ↦ g x • α`. -/
def twistedCochainComplexTensorIso (hε : ∀ (a : A) (α : M), op a • α = e a • α) :
    HomologicalComplex.tensorObj (𝒦) (𝒞) ≅ 𝒯 :=
  Hom.isoOfComponents (degreeIso hM m e) fun i j hij ↦ by
    obtain rfl : i + 1 = j := hij
    exact toTwisted_comm hM hε i

/-- The isomorphism `twistedCochainComplexTensorIso` sends `α ⊗ g` to `x ↦ g x • α`. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul
    (hε : ∀ (a : A) (α : M), op a • α = e a • α) {p q n : ℤ} (hpq : p + q = n)
    (α : (𝒦).X p) (g : (𝒞).X q) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n
        (((m.twistedCochainComplexTensorIso hM e hε).hom.f n).hom
          ((ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g))) : P → M) =
      fun x ↦
        ((map e m).freeComplexXEquiv q g : P → R) x • (gradedCochainComplexXEquiv p α : M) := by
  simp only [twistedCochainComplexTensorIso, Hom.isoOfComponents_hom_f, degreeIso]
  rw [toTwisted_ιTensorObj_apply, twistedCochainComplexXEquiv_toTwistedLinear_tmul]

end TensorComparison

section Field

variable {k : Type u} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {d : A →ₗ[k] A} {h : IsDGAlgebra 𝒜 d}
  {P : Type u} [Fintype P] {ind : P → ℤ}
  {M : Type u} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule k M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[k] M} (hM : IsDGRightModule h ℳ dM)
  (m : TwistingCocycle 𝒜 d P ind) (e : DGAlgAugmentation h)

/-- The underlying cochain complex of the coefficients. -/
local notation "𝒦" => gradedCochainComplex ℳ dM (IsDGRightModule.isHomogeneous hM)
  (fun _ x ↦ IsDGRightModule.sq_zero hM x)

/-- **The Künneth theorem for twisted complexes with coefficients acted on trivially.** Over a
field `k`, if every `a` acts on `M` through its augmentation, `α · a = ε(a) α`, the cohomology of
the twisted complex `M ⊗ ⟨P⟩` of `m` is
`Hⁿ(M ⊗ ⟨P⟩) ≅ ⨁_{p + q = n} Hᵖ(M) ⊗ H^q(k ⊗ ⟨P⟩)`, where `k ⊗ ⟨P⟩` is the free complex of the
augmented cocycle `ε ∘ m`. On the summand `Hᵖ(M) ⊗ H^q(k ⊗ ⟨P⟩)` it is the cross product followed
by `twistedCochainComplexTensorIso`. -/
def twistedCochainComplexHomologyKunnethIso (hε : ∀ (a : A) (α : M), op a • α = e a • α)
    (n : ℤ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ (𝒦).homology p)
        (fun q ↦ (freeComplex (map e m)).homology q) n ≅
      (twistedCochainComplex m dM hM).homology n :=
  asIso (homologyKunneth (𝒦) (freeComplex (map e m)) n) ≪≫
    (homologyFunctor _ _ n).mapIso (m.twistedCochainComplexTensorIso hM e hε)

/-- On the summand `Hᵖ(M) ⊗ H^q(k ⊗ ⟨P⟩)`, the Künneth isomorphism of the twisted complex is the
homology cross product followed by `twistedCochainComplexTensorIso`. -/
@[reassoc]
theorem ι_twistedCochainComplexHomologyKunnethIso_hom
    (hε : ∀ (a : A) (α : M), op a • α = e a • α) (p q n : ℤ) (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ (𝒦).homology p)
        (fun q ↦ (freeComplex (map e m)).homology q) p q n hpq ≫
      (m.twistedCochainComplexHomologyKunnethIso hM e hε n).hom =
    homologyCross (𝒦) (freeComplex (map e m)) p q n hpq ≫
      homologyMap (m.twistedCochainComplexTensorIso hM e hε).hom n := by
  simp [twistedCochainComplexHomologyKunnethIso]

end Field

end TwistingCocycle

end TauCeti
