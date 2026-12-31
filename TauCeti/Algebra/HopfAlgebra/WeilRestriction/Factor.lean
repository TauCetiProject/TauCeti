/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.BaseChange
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.RingTheory.TotallySplit
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.TensorProduct.LiftEquiv
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The factors of a Weil restriction over a splitting field

Let `B` be a commutative `K`-algebra that is finitely generated and projective as a `K`-module,
and let `G = Spec H` be an affine monoid or group scheme over `B`. Let `Ω` be a field over `B` that
splits `B` over `K`, so that `B ⊗[K] T` is the product of copies of `T` indexed by the maps
`τ : B →ₐ[K] Ω`, for every `Ω`-algebra `T`. Over `Ω` the Weil restriction `Res_{B/K} G` is then the
product of the conjugates of `G` by the maps `τ`. The structure map `B → Ω` gives one of the
factors, which is `G` over `Ω`. This file defines the projection to this factor and its inclusion:

```text
G_Ω → (Res_{B/K} G)_Ω → G_Ω.
```

The automorphisms of `Ω` over `K` move this factor to other ones. Choose automorphisms `s i` such
that `i ↦ s i ∘ (B → Ω)` is a bijection onto the maps `B →ₐ[K] Ω`. Then the identity of
`(Res_{B/K} G)_Ω` is the product over `i` of the conjugates by `s i` of the projection to the factor
followed by its inclusion. The file `TauCeti.Algebra.Bialgebra.GroupLike.WeilRestriction` uses this
to compute the characters of `Res_{B/K} G`.

## Main definitions

In the namespace `TauCeti.Algebra.WeilRestriction`:

* `factorProjection K B H Ω`: the projection `(Res_{B/K} G)_Ω → G_Ω` on coordinate rings. It is
  defined for every commutative `B`-algebra `Ω`.
* `factorInclusion K B H Ω`: the inclusion `G_Ω → (Res_{B/K} G)_Ω` on coordinate rings.

## Main results

* `factorProjection_map`, `factorInclusion_map`: the projection and the inclusion are natural in
  `Ω`.
* `algHom_ext_of_map_universalPoint`: a map from the coordinate ring of `(Res_{B/K} G)_Ω` is
  determined by its values at the images of the universal point under the maps `B →ₐ[K] Ω`.
* `factorInclusion_factorProjection`: the inclusion is a section of the projection.
* `factorInclusion_map_universalPoint_of_ne`: the composite of the inclusion with the projection to
  the factor of another map `B →ₐ[K] Ω` is trivial. `factorInclusion_smul_factorProjection` is the
  case of a conjugate of the structure map.
* `prod_scalarConj_factorProjection_comp_factorInclusion`: the identity of `(Res_{B/K} G)_Ω` is the
  product of its factors.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. II*, Publ. Math. IHÉS 60 (1984),
  §1.5.17, pp. 31–32.
* J. S. Milne, *Algebraic Groups* (2017), Lemma 14.39.
-/

public section

open WithConv Bialgebra
open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

/-! ### The components of a point -/

section Component

variable {K B H : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [CommRing H] [Bialgebra B H]
variable {T : Type*} [CommRing T] [Algebra K T]

/-- The component at `φ : B →ₐ[K] T` of a point `f` of the Weil restriction over `T`: the image of
the corresponding point `H → B ⊗[K] T` under `b ⊗ t ↦ φ b * t`. It is a point of `Spec H` over the
`B`-algebra `T` with structure map `φ`; we use a ring homomorphism to avoid changing the algebra
structure of `T`. -/
private noncomputable def component (φ : B →ₐ[K] T) (f : WeilRestriction K B H →ₐ[K] T) :
    H →+* T :=
  (Algebra.TensorProduct.productMap φ (AlgHom.id K T)).toRingHom.comp
    (homEquiv K B H T f).toRingHom

private theorem component_apply (φ : B →ₐ[K] T) (f : WeilRestriction K B H →ₐ[K] T) (h : H) :
    component φ f h = Algebra.TensorProduct.productMap φ (AlgHom.id K T) (homEquiv K B H T f h) :=
  rfl

/-- If `T` is a `B`-algebra, the component at the structure map is the value of `evalPoints`, which
is a homomorphism for the convolution products. -/
private theorem ofConv_evalPoints_id [Algebra B T] [IsScalarTower K B T]
    (f : WithConv (WeilRestriction K B H →ₐ[K] T)) (h : H) :
    (evalPoints H (AlgHom.id K T) f).ofConv h =
      component (IsScalarTower.toAlgHom K B T) f.ofConv h := by
  rw [evalPoints_apply, component_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    pointsMulEquiv_apply]
  exact DFunLike.congr_fun (f := (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B T)
    (AlgHom.id K T)).restrictScalars K)
    (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [Algebra.ofId_apply]) _

/-- The components are natural in the ring of coefficients. -/
private theorem component_comp {T' : Type*} [CommRing T'] [Algebra K T'] (g : T →ₐ[K] T')
    (φ : B →ₐ[K] T) (f : WeilRestriction K B H →ₐ[K] T) (h : H) :
    component (g.comp φ) (g.comp f) h = g (component φ f h) := by
  rw [component_apply, component_apply, homEquiv_comp, AlgHom.comp_apply]
  exact AlgHom.congr_fun (AlgHom.productMap_comp_lTensor_of_comp_eq g rfl) (homEquiv K B H T f h)

/-- The identity point of `Spec H` over the `B`-algebra `T` with structure map `φ`. -/
private noncomputable def viaCounit (φ : B →ₐ[K] T) : H →+* T :=
  φ.toRingHom.comp (counitAlgHom B H).toRingHom

omit [Module.Finite K B] [Module.Projective K B] in
private theorem viaCounit_apply (φ : B →ₐ[K] T) (h : H) :
    viaCounit φ h = φ (Coalgebra.counit (R := B) h) := rfl

/-- The components of the identity point are the identity points. -/
private theorem component_one (φ : B →ₐ[K] T) :
    component φ (1 : WithConv (WeilRestriction K B H →ₐ[K] T)).ofConv = viaCounit φ := by
  let _ : Algebra B T := φ.toRingHom.toAlgebra
  have : IsScalarTower K B T := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have h1 : evalPoints H (AlgHom.id K T) (1 : WithConv (WeilRestriction K B H →ₐ[K] T)) = 1 :=
    map_one _
  ext h
  refine (ofConv_evalPoints_id (1 : WithConv (WeilRestriction K B H →ₐ[K] T)) h).symm.trans ?_
  rw [h1, AlgHom.convOne_apply, viaCounit_apply, RingHom.algebraMap_toAlgebra,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- If `T` is a `B`-algebra, two points have the same component at the structure map if and only if
they have the same value under the homomorphism `evalPoints`. -/
private theorem component_eq_iff [Algebra B T] [IsScalarTower K B T]
    {f g : WithConv (WeilRestriction K B H →ₐ[K] T)} :
    component (IsScalarTower.toAlgHom K B T) f.ofConv =
        component (IsScalarTower.toAlgHom K B T) g.ofConv ↔
      evalPoints H (AlgHom.id K T) f = evalPoints H (AlgHom.id K T) g := by
  simp only [WithConv.ext_iff, AlgHom.ext_iff, RingHom.ext_iff, ofConv_evalPoints_id]

/-- The components of a product depend only on the components of the factors. -/
private theorem component_mul_congr (φ : B →ₐ[K] T)
    {f f' g g' : WithConv (WeilRestriction K B H →ₐ[K] T)}
    (hf : component φ f.ofConv = component φ f'.ofConv)
    (hg : component φ g.ofConv = component φ g'.ofConv) :
    component φ (f * g).ofConv = component φ (f' * g').ofConv := by
  let _ : Algebra B T := φ.toRingHom.toAlgebra
  have : IsScalarTower K B T := .of_algebraMap_eq' φ.comp_algebraMap.symm
  refine component_eq_iff.2 ?_
  rw [map_mul, map_mul, component_eq_iff.1 hf, component_eq_iff.1 hg]

/-- If all factors but one have the identity as component at `φ`, the component of the product is
that of the remaining factor. The points need not commute, so the product is that of a list. -/
private theorem component_list_prod {ι : Type*} (φ : B →ₐ[K] T)
    {l : List ι} (hl : l.Nodup) {j : ι} (hj : j ∈ l)
    {f : ι → WithConv (WeilRestriction K B H →ₐ[K] T)}
    (hf : ∀ i ∈ l, i ≠ j → component φ (f i).ofConv = viaCounit φ) :
    component φ (l.map f).prod.ofConv = component φ (f j).ofConv := by
  classical
  let _ : Algebra B T := φ.toRingHom.toAlgebra
  have : IsScalarTower K B T := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have h1 (i : ι) (hij : i ≠ j) (hi : i ∈ l) : evalPoints H (AlgHom.id K T) (f i) = 1 :=
    (component_eq_iff.1 ((hf i hi hij).trans (component_one φ).symm)).trans (map_one _)
  refine component_eq_iff.2 ?_
  rw [map_list_prod, List.map_map]
  refine (List.prod_map_eq_pow_single j _ h1).trans ?_
  rw [List.count_eq_one_of_mem hl hj, pow_one]

section Tower

variable {Ω : Type*} [CommRing Ω] [Algebra K Ω] [Algebra Ω T] [IsScalarTower K Ω T]

/-- The components at the maps `B →ₐ[K] Ω` are natural for a map of coefficients `q : T → T'` that
sends the map `φ : B → Ω` to the map `φ' : B → Ω'`. -/
private theorem component_comp_of_algebraMap {Ω' T' : Type*} [CommRing Ω'] [Algebra K Ω']
    [CommRing T'] [Algebra K T'] [Algebra Ω' T'] [IsScalarTower K Ω' T'] (q : T →ₐ[K] T')
    {φ : B →ₐ[K] Ω} {φ' : B →ₐ[K] Ω'}
    (hφ : ∀ b, q (algebraMap Ω T (φ b)) = algebraMap Ω' T' (φ' b))
    (f : WeilRestriction K B H →ₐ[K] T) (h : H) :
    component ((IsScalarTower.toAlgHom K Ω' T').comp φ') (q.comp f) h =
      q (component ((IsScalarTower.toAlgHom K Ω T).comp φ) f h) := by
  rw [← component_comp]
  exact congrArg (component · (q.comp f) h) (AlgHom.ext fun b ↦ (hφ b).symm)

/-- The component at `φ` of the universal point of the Weil restriction is the conjugate by `φ` of
the universal point `H → B ⊗[K] WeilRestriction K B H`. -/
private theorem component_includeRight (φ : B →ₐ[K] Ω) (h : H) :
    component ((IsScalarTower.toAlgHom K Ω _).comp φ) (Algebra.TensorProduct.includeRight :
      WeilRestriction K B H →ₐ[K] Ω ⊗[K] WeilRestriction K B H) h =
      Algebra.TensorProduct.map φ (AlgHom.id K _) (universalPoint K B H h) := by
  rw [component_apply, homEquiv_apply, AlgHom.comp_apply]
  generalize universalPoint K B H h = y
  induction y with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul b w => simp [Algebra.TensorProduct.algebraMap_apply]

/-- The component of a point, read from the universal point. -/
private theorem component_eq_liftEquiv (φ : B →ₐ[K] Ω) (f : WeilRestriction K B H →ₐ[K] T)
    (h : H) :
    component ((IsScalarTower.toAlgHom K Ω T).comp φ) f h = AlgHom.liftEquiv K Ω _ T f
      (Algebra.TensorProduct.map φ (AlgHom.id K _) (universalPoint K B H h)) := by
  rw [← component_includeRight, ← AlgHom.restrictScalars_apply K,
    ← component_comp_of_algebraMap _ fun b ↦ (AlgHom.liftEquiv K Ω _ T f).commutes (φ b),
    AlgHom.liftEquiv_comp_includeRight]

end Tower

end Component

/-! ### The projection to the factor of the structure map -/

section Projection

variable {K B H Ω : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [CommRing H] [Bialgebra B H] [CommRing Ω] [Algebra K Ω]
  [Algebra B Ω] [IsScalarTower K B Ω]

variable (K B H Ω) in
/-- **The projection to a factor of a Weil restriction**, on coordinate rings. For a `B`-algebra `Ω`
it is the base change to `Ω` of the homomorphism `(Res_{B/K} G)_B → G` of the universal point. -/
noncomputable def factorProjection : Ω ⊗[B] H →ₐc[Ω] Ω ⊗[K] WeilRestriction K B H :=
  (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv K B (WeilRestriction K B H) Ω).toBialgHom.comp
    (Bialgebra.TensorProduct.map (.id Ω Ω) (universalPointBialgHom K B H))

/-- The projection to the factor of the structure map sends a function `h` on `G` to the image of
its value at the universal point. -/
@[simp]
theorem factorProjection_one_tmul (h : H) :
    factorProjection K B H Ω (1 ⊗ₜ h) = Algebra.TensorProduct.map (IsScalarTower.toAlgHom K B Ω)
      (AlgHom.id K _) (universalPoint K B H h) := by
  simp [factorProjection]

/-- The projection to the factor of the structure map on pure tensors. -/
theorem factorProjection_tmul (a : Ω) (h : H) :
    factorProjection K B H Ω (a ⊗ₜ h) = a • Algebra.TensorProduct.map (IsScalarTower.toAlgHom K B Ω)
      (AlgHom.id K _) (universalPoint K B H h) := by
  rw [← factorProjection_one_tmul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **The projection to a factor is natural in the `B`-algebra `Ω`.** -/
theorem factorProjection_map {Ω' : Type*} [CommRing Ω'] [Algebra K Ω'] [Algebra B Ω']
    [IsScalarTower K B Ω'] (g : Ω →ₐ[B] Ω') (x : Ω ⊗[B] H) :
    factorProjection K B H Ω' (Algebra.TensorProduct.map g (AlgHom.id B H) x) =
      Algebra.TensorProduct.map (g.restrictScalars K) (AlgHom.id K _)
        (factorProjection K B H Ω x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    have hg : (g.restrictScalars K).comp (IsScalarTower.toAlgHom K B Ω) =
        IsScalarTower.toAlgHom K B Ω' := AlgHom.ext g.commutes
    rw [Algebra.TensorProduct.map_tmul, factorProjection_tmul, factorProjection_tmul,
      AlgHom.id_apply, ← hg, ← AlgHom.id_comp (AlgHom.id K (WeilRestriction K B H)),
      Algebra.TensorProduct.map_comp, AlgHom.comp_apply, AlgHom.id_comp,
      Algebra.TensorProduct.map_apply_eq_map (g.restrictScalars K),
      Algebra.TensorProduct.map_apply_eq_map (g.restrictScalars K), AlgHom.tensorProduct_map_smul,
      AlgHom.restrictScalars_apply]

/-- The conjugate by `σ` of the projection to the factor of the structure map is the projection to
the factor of `σ ∘ (B → Ω)`. -/
theorem smul_factorProjection_tmul (σ : Ω ≃ₐ[K] Ω) (a : Ω) (h : H) :
    σ • factorProjection K B H Ω (a ⊗ₜ h) = σ a • Algebra.TensorProduct.map
      (σ • IsScalarTower.toAlgHom K B Ω) (AlgHom.id K _) (universalPoint K B H h) := by
  rw [factorProjection_tmul, ScalarAut.smul_smulₛₗ, ← ScalarAut.algebraTensorProductMap_eq_smul,
    ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgEquiv.smul_algHom_def]

/-- The projection to the factor of the structure map commutes with the automorphisms over `B`. -/
theorem smul_factorProjection (σ : Ω ≃ₐ[B] Ω) (x : Ω ⊗[B] H) :
    σ.restrictScalars K • factorProjection K B H Ω x = factorProjection K B H Ω (σ • x) := by
  rw [← ScalarAut.algebraTensorProductMap_eq_smul, ← ScalarAut.algebraTensorProductMap_eq_smul]
  exact (factorProjection_map σ.toAlgHom x).symm

end Projection

/-! ### The inclusion of the factor of the structure map -/

section Split

variable {K B H Ω : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [CommRing H] [Bialgebra B H] [Field Ω] [Algebra K Ω]
  [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)]
variable {T : Type*} [CommRing T] [Algebra K T] [Algebra Ω T] [IsScalarTower K Ω T]

/-- A point over an `Ω`-algebra is determined by its components at the maps `B →ₐ[K] Ω`. -/
private theorem component_ext {f g : WeilRestriction K B H →ₐ[K] T}
    (h : ∀ φ : B →ₐ[K] Ω, component ((IsScalarTower.toAlgHom K Ω T).comp φ) f =
      component ((IsScalarTower.toAlgHom K Ω T).comp φ) g) : f = g :=
  (homEquiv K B H T).injective <| (IsFiniteSplit.algHomTensorProductEquivPi K Ω B H T).injective <|
    funext fun φ ↦ Subtype.ext <| RingHom.ext fun x ↦ by
      rw [IsFiniteSplit.algHomTensorProductEquivPi_apply,
        IsFiniteSplit.algHomTensorProductEquivPi_apply]
      exact RingHom.congr_fun (h φ) x

/-- **A map from the coordinate ring of `(Res_{B/K} G)_Ω` is determined by the conjugates of the
universal point.** Let `Ω` be a field that splits `B` over `K`. Two maps of `Ω`-algebras from this
ring are equal if they agree at the images `φ ⊗ id` of the universal point under all maps
`φ : B →ₐ[K] Ω`. -/
theorem algHom_ext_of_map_universalPoint {A : Type*} [CommRing A] [Algebra Ω A]
    {F G : Ω ⊗[K] WeilRestriction K B H →ₐ[Ω] A}
    (h : ∀ (φ : B →ₐ[K] Ω) (x : H),
      F (Algebra.TensorProduct.map φ (AlgHom.id K _) (universalPoint K B H x)) =
        G (Algebra.TensorProduct.map φ (AlgHom.id K _) (universalPoint K B H x))) : F = G := by
  let _ : Algebra K A := Algebra.compHom A (algebraMap K Ω)
  have : IsScalarTower K Ω A := .of_algebraMap_eq' rfl
  refine (AlgHom.liftEquiv K Ω _ A).symm.injective <| component_ext (Ω := Ω) fun φ ↦
    RingHom.ext fun x ↦ ?_
  rw [component_eq_liftEquiv, component_eq_liftEquiv, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, h]

variable [Algebra B Ω] [IsScalarTower K B Ω]

variable (K B H Ω) in
/-- The point of the Weil restriction over `Ω ⊗[B] H` whose component at the structure map
`B → Ω` is the universal point of `Spec H` over `Ω`, and whose other components are the identity. -/
private noncomputable def inclusionPoint : WeilRestriction K B H →ₐ[K] Ω ⊗[B] H :=
  open scoped Classical in
  (homEquiv K B H _).symm <| (IsFiniteSplit.algHomTensorProductEquivPi K Ω B H _).symm fun φ ↦
    if hφ : φ = IsScalarTower.toAlgHom K B Ω then
      ⟨(Algebra.TensorProduct.includeRight : H →ₐ[B] Ω ⊗[B] H).toRingHom, RingHom.ext fun b ↦ by
        subst hφ
        exact ((Algebra.TensorProduct.includeRight : H →ₐ[B] Ω ⊗[B] H).commutes b).trans
          (IsScalarTower.algebraMap_apply B Ω (Ω ⊗[B] H) b)⟩
    else ⟨(algebraMap Ω _).comp (viaCounit φ), RingHom.ext fun b ↦ by
        simp [viaCounit_apply]⟩

/-- The component of `inclusionPoint` at the structure map is the universal point. -/
private theorem component_inclusionPoint_self (h : H) :
    component ((IsScalarTower.toAlgHom K Ω _).comp (IsScalarTower.toAlgHom K B Ω))
      (inclusionPoint K B H Ω) h = 1 ⊗ₜ h := by
  rw [component_apply, inclusionPoint, Equiv.apply_symm_apply,
    IsFiniteSplit.productMap_algHomTensorProductEquivPi_symm_apply, dite_eq_left rfl]
  simp

/-- The other components of `inclusionPoint` are the identity. -/
private theorem component_inclusionPoint_of_ne {φ : B →ₐ[K] Ω}
    (hφ : φ ≠ IsScalarTower.toAlgHom K B Ω) :
    component ((IsScalarTower.toAlgHom K Ω _).comp φ) (inclusionPoint K B H Ω) =
      viaCounit ((IsScalarTower.toAlgHom K Ω _).comp φ) := by
  ext h
  rw [component_apply, inclusionPoint, Equiv.apply_symm_apply,
    IsFiniteSplit.productMap_algHomTensorProductEquivPi_symm_apply, dite_eq_right hφ]
  simp [viaCounit_apply]

/-- The point of the Weil restriction whose component at the structure map is `x`, and whose other
components are the identity. -/
private noncomputable def extendByOne (x : WithConv (Ω ⊗[B] H →ₐ[Ω] T)) :
    WithConv (WeilRestriction K B H →ₐ[K] T) :=
  toConv ((x.ofConv.restrictScalars K).comp (inclusionPoint K B H Ω))

/-- The component of `extendByOne x` at the structure map is `x`. -/
private theorem component_extendByOne_self (x : WithConv (Ω ⊗[B] H →ₐ[Ω] T)) (h : H) :
    component ((IsScalarTower.toAlgHom K Ω T).comp (IsScalarTower.toAlgHom K B Ω))
      (extendByOne x).ofConv h = x.ofConv (1 ⊗ₜ h) := by
  rw [← component_inclusionPoint_self (K := K) h, ← AlgHom.restrictScalars_apply K,
    ← component_comp_of_algebraMap (x.ofConv.restrictScalars K) fun b ↦
      x.ofConv.commutes (IsScalarTower.toAlgHom K B Ω b), extendByOne, ofConv_toConv]

/-- The other components of `extendByOne x` are the identity. -/
private theorem component_extendByOne_of_ne (x : WithConv (Ω ⊗[B] H →ₐ[Ω] T)) {φ : B →ₐ[K] Ω}
    (hφ : φ ≠ IsScalarTower.toAlgHom K B Ω) :
    component ((IsScalarTower.toAlgHom K Ω T).comp φ) (extendByOne x).ofConv =
      viaCounit ((IsScalarTower.toAlgHom K Ω T).comp φ) := by
  ext h
  rw [extendByOne, ofConv_toConv, component_comp_of_algebraMap _ fun b ↦ x.ofConv.commutes (φ b),
    component_inclusionPoint_of_ne hφ]
  simp only [viaCounit_apply, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    AlgHom.restrictScalars_apply, AlgHom.commutes]

private theorem extendByOne_mul (x y : WithConv (Ω ⊗[B] H →ₐ[Ω] T)) :
    extendByOne (K := K) (x * y) = extendByOne x * extendByOne y := by
  refine WithConv.ext (component_ext (Ω := Ω) fun φ ↦ ?_)
  by_cases hφ : φ = IsScalarTower.toAlgHom K B Ω
  · subst hφ
    let _ : Algebra B T := ((algebraMap Ω T).comp (algebraMap B Ω)).toAlgebra
    have : IsScalarTower B Ω T := .of_algebraMap_eq' rfl
    have : IsScalarTower K B T := .of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply K Ω T, IsScalarTower.algebraMap_apply K B Ω,
        IsScalarTower.algebraMap_apply B Ω T]
    have hmap : IsScalarTower.toAlgHom K B T =
        (IsScalarTower.toAlgHom K Ω T).comp (IsScalarTower.toAlgHom K B Ω) :=
      AlgHom.ext fun b ↦ IsScalarTower.algebraMap_apply B Ω T b
    have key (z : WithConv (Ω ⊗[B] H →ₐ[Ω] T)) : evalPoints H (AlgHom.id K T) (extendByOne z) =
        AlgHom.baseChangePointsMulEquiv.symm z := by
      ext h
      rw [ofConv_evalPoints_id, AlgHom.baseChangePointsMulEquiv_symm_apply, hmap,
        component_extendByOne_self]
    ext h
    refine (component_extendByOne_self _ h).trans ?_
    rw [← AlgHom.baseChangePointsMulEquiv_symm_apply, map_mul, ← key, ← key, ← map_mul,
      ofConv_evalPoints_id, hmap]
  · rw [component_extendByOne_of_ne _ hφ, ← component_one, ← one_mul 1]
    exact component_mul_congr _ (by rw [component_extendByOne_of_ne _ hφ, component_one])
      (by rw [component_extendByOne_of_ne _ hφ, component_one])

private theorem extendByOne_one :
    extendByOne (K := K) (1 : WithConv (Ω ⊗[B] H →ₐ[Ω] T)) = 1 := by
  refine WithConv.ext (component_ext (Ω := Ω) fun φ ↦ ?_)
  rw [component_one]
  by_cases hφ : φ = IsScalarTower.toAlgHom K B Ω
  · subst hφ
    ext h
    rw [component_extendByOne_self, AlgHom.convOne_apply, viaCounit_apply]
    simp [Algebra.algebraMap_eq_smul_one]
  · exact component_extendByOne_of_ne _ hφ

/-- On points, the `Ω`-algebra map of `inclusionPoint` is `extendByOne`. -/
private theorem comp_liftEquiv_inclusionPoint (x : WithConv (Ω ⊗[B] H →ₐ[Ω] T)) :
    toConv (x.ofConv.comp (AlgHom.liftEquiv K Ω _ _ (inclusionPoint K B H Ω))) =
      AlgHom.baseChangePointsMulEquiv (extendByOne x) := by
  refine WithConv.ext <| (AlgHom.liftEquiv K Ω _ _).symm.injective <| AlgHom.ext fun w ↦ ?_
  simp [extendByOne]

variable (K B H Ω) in
/-- **The inclusion of a factor of a Weil restriction**, on coordinate rings. Let `Ω` be a field
over `B` that splits `B` over `K`. Over `Ω` the group `Res_{B/K} G` is the product of the conjugates
of `G` by the maps `B →ₐ[K] Ω`, and this is the inclusion `G_Ω → (Res_{B/K} G)_Ω` of the factor of
the structure map `B → Ω`. It is a section of the projection `factorProjection K B H Ω`, see
`factorInclusion_factorProjection`. -/
noncomputable def factorInclusion : Ω ⊗[K] WeilRestriction K B H →ₐc[Ω] Ω ⊗[B] H :=
  .ofAlgHom (AlgHom.liftEquiv K Ω _ _ (inclusionPoint K B H Ω))
    (by
      have h := comp_liftEquiv_inclusionPoint (K := K) (1 : WithConv (Ω ⊗[B] H →ₐ[Ω] Ω))
      rw [extendByOne_one, map_one] at h
      simpa [AlgHom.convOne_def, Subsingleton.elim (Algebra.ofId Ω Ω) (.id Ω Ω)] using h)
    (AlgHom.map_comp_comulAlgHom_of_mul _ fun f g ↦ by
      rw [comp_liftEquiv_inclusionPoint, comp_liftEquiv_inclusionPoint,
        comp_liftEquiv_inclusionPoint, extendByOne_mul, map_mul])

/-- The algebra map underlying `factorInclusion` is the extension of `inclusionPoint` to `Ω`. -/
private theorem factorInclusion_apply (x : Ω ⊗[K] WeilRestriction K B H) :
    factorInclusion K B H Ω x = AlgHom.liftEquiv K Ω _ _ (inclusionPoint K B H Ω) x := rfl

private theorem factorInclusion_tmul (a : Ω) (w : WeilRestriction K B H) :
    factorInclusion K B H Ω (a ⊗ₜ w) = a • inclusionPoint K B H Ω w := by
  rw [factorInclusion_apply, AlgHom.liftEquiv_tmul]

/-- The composite of the inclusion with the projection to the factor of `φ` is the component of
`inclusionPoint` at `φ`. -/
private theorem factorInclusion_map_universalPoint (φ : B →ₐ[K] Ω) (h : H) :
    factorInclusion K B H Ω
        (Algebra.TensorProduct.map φ (AlgHom.id K _) (universalPoint K B H h)) =
      component ((IsScalarTower.toAlgHom K Ω _).comp φ) (inclusionPoint K B H Ω) h := by
  rw [factorInclusion_apply, component_eq_liftEquiv]

/-- **The inclusion of the factor of the structure map is a section of the projection.** -/
@[simp]
theorem factorInclusion_factorProjection (x : Ω ⊗[B] H) :
    factorInclusion K B H Ω (factorProjection K B H Ω x) = x := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a h =>
    rw [factorProjection_tmul, map_smul, factorInclusion_map_universalPoint,
      component_inclusionPoint_self, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **The inclusion of a factor followed by the projection to another factor is trivial.** The
function `h` on `G` gives the function `φ ⊗ id` of the universal point on the factor of a map
`φ : B →ₐ[K] Ω`. If `φ` is not the structure map, the restriction of this function to the factor of
the structure map is the constant given by the value of `h` at the identity. -/
theorem factorInclusion_map_universalPoint_of_ne {φ : B →ₐ[K] Ω}
    (hφ : φ ≠ IsScalarTower.toAlgHom K B Ω) (h : H) :
    factorInclusion K B H Ω
        (Algebra.TensorProduct.map φ (AlgHom.id K _) (universalPoint K B H h)) =
      algebraMap Ω _ (φ (Coalgebra.counit h)) := by
  rw [factorInclusion_map_universalPoint, component_inclusionPoint_of_ne hφ, viaCounit_apply,
    AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]

/-- The composite of the inclusion with the projection to the factor of `σ ∘ (B → Ω)` is trivial,
for an automorphism `σ` of `Ω` over `K` that moves the structure map. -/
theorem factorInclusion_smul_factorProjection {σ : Ω ≃ₐ[K] Ω}
    (hσ : σ • IsScalarTower.toAlgHom K B Ω ≠ IsScalarTower.toAlgHom K B Ω) (x : Ω ⊗[B] H) :
    factorInclusion K B H Ω (σ • factorProjection K B H Ω x) =
      algebraMap Ω _ (σ (Coalgebra.counit x)) := by
  induction x with
  | add x y hx hy =>
    rw [map_add, ScalarAut.smul_add_tensor, map_add, hx, hy, map_add, map_add, map_add]
  | tmul a h =>
    rw [smul_factorProjection_tmul, map_smul, factorInclusion_map_universalPoint_of_ne hσ]
    simp [Algebra.smul_def, mul_comm]

/-- The point `inclusionPoint` is natural in the field `Ω` over `B`. -/
private theorem map_comp_inclusionPoint {Ω' : Type*} [Field Ω'] [Algebra K Ω']
    [Algebra.IsFiniteSplit Ω' (Ω' ⊗[K] B)] [Algebra B Ω'] [IsScalarTower K B Ω'] (g : Ω →ₐ[B] Ω') :
    ((Algebra.TensorProduct.map g (AlgHom.id B H)).restrictScalars K).comp
      (inclusionPoint K B H Ω) = inclusionPoint K B H Ω' := by
  let _ : Algebra Ω Ω' := g.toRingHom.toAlgebra
  have : IsScalarTower B Ω Ω' := .of_algebraMap_eq' g.comp_algebraMap.symm
  have : IsScalarTower K Ω Ω' := .of_algebraMap_eq' (g.restrictScalars K).comp_algebraMap.symm
  refine component_ext (Ω := Ω) fun φ ↦ RingHom.ext fun h ↦ ?_
  have hφ : (IsScalarTower.toAlgHom K Ω (Ω' ⊗[B] H)).comp φ =
      (IsScalarTower.toAlgHom K Ω' (Ω' ⊗[B] H)).comp ((g.restrictScalars K).comp φ) :=
    AlgHom.ext fun b ↦ IsScalarTower.algebraMap_apply Ω Ω' (Ω' ⊗[B] H) (φ b)
  have hst : (g.restrictScalars K).comp (IsScalarTower.toAlgHom K B Ω) =
      IsScalarTower.toAlgHom K B Ω' := AlgHom.ext g.commutes
  rw [hφ, component_comp_of_algebraMap (Ω := Ω) (φ := φ) _ fun b ↦ by simp]
  by_cases h1 : φ = IsScalarTower.toAlgHom K B Ω
  · rw [h1, hst, component_inclusionPoint_self, component_inclusionPoint_self]
    simp
  · have h2 : (g.restrictScalars K).comp φ ≠ IsScalarTower.toAlgHom K B Ω' := fun h ↦
      h1 (AlgHom.ext fun b ↦ g.toRingHom.injective (DFunLike.congr_fun (h.trans hst.symm) b))
    rw [component_inclusionPoint_of_ne h1, component_inclusionPoint_of_ne h2]
    simp [viaCounit_apply]

/-- **The inclusion of a factor is natural in the field `Ω` over `B`.** -/
theorem factorInclusion_map {Ω' : Type*} [Field Ω'] [Algebra K Ω']
    [Algebra.IsFiniteSplit Ω' (Ω' ⊗[K] B)] [Algebra B Ω'] [IsScalarTower K B Ω'] (g : Ω →ₐ[B] Ω')
    (x : Ω ⊗[K] WeilRestriction K B H) :
    factorInclusion K B H Ω'
        (Algebra.TensorProduct.map (g.restrictScalars K) (AlgHom.id K _) x) =
      Algebra.TensorProduct.map g (AlgHom.id B H) (factorInclusion K B H Ω x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a w =>
    rw [Algebra.TensorProduct.map_tmul, factorInclusion_tmul, factorInclusion_tmul,
      ← map_comp_inclusionPoint g, Algebra.TensorProduct.map_apply_eq_map,
      AlgHom.tensorProduct_map_smul, ← Algebra.TensorProduct.map_apply_eq_map]
    simp only [AlgHom.id_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply]

/-- The inclusion of the factor commutes with the automorphisms over `B`. -/
theorem factorInclusion_smul (u : Ω ≃ₐ[B] Ω) (x : Ω ⊗[K] WeilRestriction K B H) :
    factorInclusion K B H Ω (u.restrictScalars K • x) = u • factorInclusion K B H Ω x := by
  rw [← ScalarAut.algebraTensorProductMap_eq_smul, ← ScalarAut.algebraTensorProductMap_eq_smul]
  exact factorInclusion_map u.toAlgHom x

/-! ### The product of the factors -/

variable (K B H Ω) in
/-- The point of the Weil restriction over its own coordinate ring that is the factor of the
universal point at `σ ∘ (B → Ω)`: the other components are the identity. -/
private noncomputable def factorPoint (σ : Ω ≃ₐ[K] Ω) :
    WithConv (WeilRestriction K B H →ₐ[K] Ω ⊗[K] WeilRestriction K B H) :=
  toConv ((Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K _)).comp
    (extendByOne (toConv (factorProjection K B H Ω : _ →ₐ[Ω] _))).ofConv)

/-- Over `Ω`, the point `factorPoint K B H Ω σ` is the conjugate by `σ` of the projection to the
factor of the structure map followed by its inclusion. -/
private theorem baseChangePointsMulEquiv_factorPoint (σ : Ω ≃ₐ[K] Ω) :
    AlgHom.baseChangePointsMulEquiv (K := Ω) (factorPoint K B H Ω σ) =
      toConv (((factorProjection K B H Ω).comp (factorInclusion K B H Ω) :
        Ω ⊗[K] WeilRestriction K B H →ₐ[Ω] Ω ⊗[K] WeilRestriction K B H).scalarConj σ) := by
  refine WithConv.ext (Algebra.TensorProduct.ext' fun a w ↦ ?_)
  simp [factorPoint, extendByOne, factorInclusion_tmul,
    ← ScalarAut.algebraTensorProductMap_eq_smul]

/-- At `σ ∘ (B → Ω)`, `factorPoint K B H Ω σ` has the component of the universal point. -/
private theorem component_factorPoint_self (σ : Ω ≃ₐ[K] Ω) (h : H) :
    component ((IsScalarTower.toAlgHom K Ω _).comp (σ • IsScalarTower.toAlgHom K B Ω))
      (factorPoint K B H Ω σ).ofConv h =
      component ((IsScalarTower.toAlgHom K Ω _).comp (σ • IsScalarTower.toAlgHom K B Ω))
      (Algebra.TensorProduct.includeRight :
        WeilRestriction K B H →ₐ[K] Ω ⊗[K] WeilRestriction K B H) h := by
  have h1 := smul_factorProjection_tmul (K := K) (B := B) σ 1 h
  rw [map_one, one_smul] at h1
  rw [component_includeRight, ← h1, ← ScalarAut.algebraTensorProductMap_eq_smul, factorPoint,
    ofConv_toConv, component_comp_of_algebraMap (φ := IsScalarTower.toAlgHom K B Ω) _ fun b ↦ by
      simp [Algebra.TensorProduct.algebraMap_apply], component_extendByOne_self, ofConv_toConv,
    BialgHom.coe_toAlgHom]

/-- The other components of `factorPoint K B H Ω σ` are the identity. -/
private theorem component_factorPoint_of_ne (σ : Ω ≃ₐ[K] Ω) {φ : B →ₐ[K] Ω}
    (hφ : φ ≠ σ • IsScalarTower.toAlgHom K B Ω) :
    component ((IsScalarTower.toAlgHom K Ω _).comp φ) (factorPoint K B H Ω σ).ofConv =
      viaCounit ((IsScalarTower.toAlgHom K Ω _).comp φ) := by
  obtain ⟨φ, rfl⟩ := MulAction.surjective σ φ
  ext h
  rw [factorPoint, ofConv_toConv, component_comp_of_algebraMap (φ := φ) _ fun b ↦ by
      simp [Algebra.TensorProduct.algebraMap_apply],
    component_extendByOne_of_ne _ (by simpa using hφ)]
  simp [viaCounit_apply, Algebra.TensorProduct.algebraMap_apply]

/-- **Over `Ω` the Weil restriction is the product of its factors.** Let `s i` be automorphisms of
`Ω` over `K` such that the composites `s i ∘ (B → Ω)` are the distinct maps `B →ₐ[K] Ω`. The
identity of `(Res_{B/K} G)_Ω` is the product over `i` of the endomorphisms that project to the
factor of `s i ∘ (B → Ω)` and include it again. They are the conjugates by `s i` of the endomorphism
for the structure map. Points of `G` need not commute, so the product is that of a list. -/
theorem prod_scalarConj_factorProjection_comp_factorInclusion {ι : Type*} [Fintype ι]
    {s : ι → Ω ≃ₐ[K] Ω} (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω) :
    ((Finset.univ : Finset ι).toList.map fun i ↦
      toConv (((factorProjection K B H Ω).comp (factorInclusion K B H Ω) :
        Ω ⊗[K] WeilRestriction K B H →ₐ[Ω] Ω ⊗[K] WeilRestriction K B H).scalarConj (s i))).prod =
      toConv (AlgHom.id Ω (Ω ⊗[K] WeilRestriction K B H)) := by
  have h : ((Finset.univ : Finset ι).toList.map fun i ↦ factorPoint K B H Ω (s i)).prod =
      toConv Algebra.TensorProduct.includeRight := by
    refine WithConv.ext (component_ext (Ω := Ω) fun φ ↦ ?_)
    obtain ⟨i, rfl⟩ := hs.2 φ
    rw [component_list_prod _ (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ i))
      fun j _ hj ↦ component_factorPoint_of_ne _ fun h ↦ hj (hs.1 h).symm]
    exact RingHom.ext (component_factorPoint_self _)
  have h' := congrArg (AlgHom.baseChangePointsMulEquiv (K := Ω)) h
  rw [map_list_prod, List.map_map] at h'
  refine (congrArg List.prod (List.map_congr_left fun i _ ↦
    (baseChangePointsMulEquiv_factorPoint (s i)).symm)).trans (h'.trans ?_)
  exact WithConv.ext (Algebra.TensorProduct.ext' fun a w ↦ by simp [TensorProduct.smul_tmul'])

end Split

end TauCeti.Algebra.WeilRestriction
