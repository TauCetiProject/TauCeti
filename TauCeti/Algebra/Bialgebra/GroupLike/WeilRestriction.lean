/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.RingTheory.TotallySplit
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# The characters of a Weil restriction

Let `B` be a commutative `K`-algebra that is finitely generated and projective as a `K`-module,
and let `G = Spec H` be an affine monoid or group scheme over `B`. Let `Ω` be a field over `B` that
splits `B` over `K`, so that `B ⊗[K] T` is the product of copies of `T` indexed by the maps
`τ : B →ₐ[K] Ω`, for every `Ω`-algebra `T`. Over `Ω` the Weil restriction `Res_{B/K} G` is then the
product of the conjugates of `G` by the maps `τ`. The structure map `B → Ω` gives one of the
factors, which is `G` over `Ω`. We define the projection to this factor and its inclusion:

```text
G_Ω → (Res_{B/K} G)_Ω → G_Ω.
```

The automorphisms of `Ω` over `K` move this factor to the other ones. Choose automorphisms `s i`
such that `i ↦ s i ∘ (B → Ω)` is a bijection onto the maps `B →ₐ[K] Ω`. Such a choice exists if
these automorphisms act transitively on the maps, for example if `B` is a field that is finite
separable over `K` and `Ω` is an algebraic closure. We show that every character `y` of
`Res_{B/K} G` over `Ω` is the product over `i` of the pullbacks of its restrictions to the factors.
Hence the characters of `Res_{B/K} G` over `Ω` are the families of characters of `G` over `Ω`
indexed by `i`. The automorphisms of `Ω` over `K` act on these families by the formula for an
induced module. If the characters of `G` span the coordinate ring over `Ω`, so do the characters of
`Res_{B/K} G`.

## Main definitions

In the namespace `TauCeti.Algebra.WeilRestriction`:

* `factorProjection K B H Ω`: the projection `(Res_{B/K} G)_Ω → G_Ω` on coordinate rings.
* `factorInclusion K B H Ω`: the inclusion `G_Ω → (Res_{B/K} G)_Ω` on coordinate rings.
* `groupLikeEquiv hs`: the isomorphism from the families of characters of `G` over `Ω` to the
  characters of `Res_{B/K} G` over `Ω`.

## Main results

* `factorProjection_map`: the projection is natural in `Ω`.
* `factorInclusion_factorProjection`: the inclusion is a section of the projection.
* `factorInclusion_smul_factorProjection`: the composite of the inclusion with a conjugate of the
  projection to another factor is trivial.
* `prod_smul_factorProjection_factorInclusion`: a character is the product of the pullbacks of its
  restrictions to the factors.
* `groupLikeEquiv_symm_smul`: the action of the automorphisms of `Ω` over `K` on the families.
* `span_groupLike_eq_top`: the characters of `Res_{B/K} G` span the coordinate ring over `Ω` if the
  characters of `G` do.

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
  generalize homEquiv K B H T f h = y
  induction y with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul b t => simp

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
  rw [h1, AlgHom.convOne_apply]
  rfl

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

/-- **The projection to a factor is natural in the field `Ω` over `B`.** -/
theorem factorProjection_map {Ω' : Type*} [CommRing Ω'] [Algebra K Ω'] [Algebra B Ω']
    [IsScalarTower K B Ω'] (g : Ω →ₐ[B] Ω') (x : Ω ⊗[B] H) :
    factorProjection K B H Ω' (Algebra.TensorProduct.map g (AlgHom.id B H) x) =
      Algebra.TensorProduct.map (g.restrictScalars K) (AlgHom.id K _)
        (factorProjection K B H Ω x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    rw [Algebra.TensorProduct.map_tmul, factorProjection_tmul, factorProjection_tmul]
    rw [AlgHom.id_apply]
    generalize universalPoint K B H h = y
    induction y with
    | add y z hy hz => simp only [map_add, smul_add, hy, hz]
    | tmul b w => simp [TensorProduct.smul_tmul']

/-- The conjugate by `σ` of the projection to the factor of the structure map is the projection to
the factor of `σ ∘ (B → Ω)`. -/
theorem smul_factorProjection_tmul (σ : Ω ≃ₐ[K] Ω) (a : Ω) (h : H) :
    σ • factorProjection K B H Ω (a ⊗ₜ h) = σ a • Algebra.TensorProduct.map
      (σ • IsScalarTower.toAlgHom K B Ω) (AlgHom.id K _) (universalPoint K B H h) := by
  rw [factorProjection_tmul, ScalarAut.smul_smulₛₗ]
  congr 1
  generalize universalPoint K B H h = y
  induction y with
  | add y z hy hz => rw [map_add, ScalarAut.smul_add_tensor, hy, hz, map_add]
  | tmul b w => simp [ScalarAut.smul_tmul]

/-- The projection to the factor of the structure map commutes with the automorphisms over `B`. -/
theorem smul_factorProjection (σ : Ω ≃ₐ[B] Ω) (x : Ω ⊗[B] H) :
    σ.restrictScalars K • factorProjection K B H Ω x = factorProjection K B H Ω (σ • x) := by
  induction x with
  | add x y hx hy =>
    rw [map_add, ScalarAut.smul_add_tensor, ScalarAut.smul_add_tensor, hx, hy, map_add]
  | tmul a h =>
    rw [smul_factorProjection_tmul, ScalarAut.smul_tmul, factorProjection_tmul]
    have : σ.restrictScalars K • IsScalarTower.toAlgHom K B Ω = IsScalarTower.toAlgHom K B Ω :=
      AlgHom.ext σ.commutes
    rw [this]
    rfl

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
  rfl

/-- The other components of `inclusionPoint` are the identity. -/
private theorem component_inclusionPoint_of_ne {φ : B →ₐ[K] Ω}
    (hφ : φ ≠ IsScalarTower.toAlgHom K B Ω) :
    component ((IsScalarTower.toAlgHom K Ω _).comp φ) (inclusionPoint K B H Ω) =
      viaCounit ((IsScalarTower.toAlgHom K Ω _).comp φ) := by
  ext h
  rw [component_apply, inclusionPoint, Equiv.apply_symm_apply,
    IsFiniteSplit.productMap_algHomTensorProductEquivPi_symm_apply, dite_eq_right hφ]
  rfl

omit [Module.Finite K B] [Module.Projective K B] [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)]
  [Algebra B Ω] [IsScalarTower K B Ω] in
private theorem restrictScalars_comp_toAlgHom {R : Type*} [CommRing R] [Algebra K R] [Algebra Ω R]
    [IsScalarTower K Ω R] (x : R →ₐ[Ω] T) (φ : B →ₐ[K] Ω) :
    (x.restrictScalars K).comp ((IsScalarTower.toAlgHom K Ω R).comp φ) =
      (IsScalarTower.toAlgHom K Ω T).comp φ :=
  AlgHom.ext fun b ↦ x.commutes (φ b)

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
    ← component_comp, restrictScalars_comp_toAlgHom]
  rfl

/-- The other components of `extendByOne x` are the identity. -/
private theorem component_extendByOne_of_ne (x : WithConv (Ω ⊗[B] H →ₐ[Ω] T)) {φ : B →ₐ[K] Ω}
    (hφ : φ ≠ IsScalarTower.toAlgHom K B Ω) :
    component ((IsScalarTower.toAlgHom K Ω T).comp φ) (extendByOne x).ofConv =
      viaCounit ((IsScalarTower.toAlgHom K Ω T).comp φ) := by
  ext h
  rw [← restrictScalars_comp_toAlgHom x.ofConv, extendByOne, ofConv_toConv, component_comp,
    component_inclusionPoint_of_ne hφ]
  rfl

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
    have key (z : WithConv (Ω ⊗[B] H →ₐ[Ω] T)) : evalPoints H (AlgHom.id K T) (extendByOne z) =
        AlgHom.baseChangePointsMulEquiv.symm z := by
      ext h
      rw [ofConv_evalPoints_id, AlgHom.baseChangePointsMulEquiv_symm_apply,
        ← component_extendByOne_self (K := K)]
      rfl
    ext h
    refine (component_extendByOne_self _ h).trans ?_
    rw [← AlgHom.baseChangePointsMulEquiv_symm_apply, map_mul, ← key, ← key, ← map_mul,
      ofConv_evalPoints_id]
    rfl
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

private theorem factorInclusion_tmul (a : Ω) (w : WeilRestriction K B H) :
    factorInclusion K B H Ω (a ⊗ₜ w) = a • inclusionPoint K B H Ω w :=
  AlgHom.liftEquiv_tmul ..

omit [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)] [Algebra B Ω] [IsScalarTower K B Ω] in
/-- The component of a point, read from the universal point. -/
private theorem component_eq_liftEquiv (φ : B →ₐ[K] Ω) (f : WeilRestriction K B H →ₐ[K] T)
    (h : H) :
    component ((IsScalarTower.toAlgHom K Ω T).comp φ) f h = AlgHom.liftEquiv K Ω _ T f
      (Algebra.TensorProduct.map φ (AlgHom.id K _) (universalPoint K B H h)) := by
  rw [component_apply, homEquiv_apply, AlgHom.comp_apply]
  generalize universalPoint K B H h = y
  induction y with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul b w => simp [Algebra.smul_def]

/-- **The inclusion of the factor of the structure map is a section of the projection.** -/
@[simp]
theorem factorInclusion_factorProjection (x : Ω ⊗[B] H) :
    factorInclusion K B H Ω (factorProjection K B H Ω x) = x := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a h =>
    rw [factorProjection_tmul, map_smul]
    refine (congrArg (a • ·) ((component_eq_liftEquiv _ _ h).symm.trans
      (component_inclusionPoint_self h))).trans ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **The inclusion of a factor followed by the projection to another factor is trivial.** Here the
other factor is the one of `σ ∘ (B → Ω)`, for an automorphism `σ` of `Ω` over `K` that moves the
structure map. -/
theorem factorInclusion_smul_factorProjection {σ : Ω ≃ₐ[K] Ω}
    (hσ : σ • IsScalarTower.toAlgHom K B Ω ≠ IsScalarTower.toAlgHom K B Ω) (x : Ω ⊗[B] H) :
    factorInclusion K B H Ω (σ • factorProjection K B H Ω x) =
      algebraMap Ω _ (σ (Coalgebra.counit x)) := by
  induction x with
  | add x y hx hy =>
    rw [map_add, ScalarAut.smul_add_tensor, map_add, hx, hy, map_add, map_add, map_add]
  | tmul a h =>
    rw [smul_factorProjection_tmul, map_smul]
    refine (congrArg (σ a • ·) ((component_eq_liftEquiv _ _ h).symm.trans
      (RingHom.congr_fun (component_inclusionPoint_of_ne hσ) h))).trans ?_
    simp [viaCounit_apply, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, mul_comm]

/-! ### Characters -/

section Decomposition

variable {ι : Type*}

variable (K B H Ω) in
/-- The point of the Weil restriction over its own coordinate ring that is the factor of the
universal point at `σ ∘ (B → Ω)`: the other components are the identity. -/
private noncomputable def factorPoint (σ : Ω ≃ₐ[K] Ω) :
    WithConv (WeilRestriction K B H →ₐ[K] Ω ⊗[K] WeilRestriction K B H) :=
  toConv ((Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K _)).comp
    (extendByOne (toConv (factorProjection K B H Ω : _ →ₐ[Ω] _))).ofConv)

/-- On coordinate rings over `Ω`, the point `factorPoint K B H Ω σ` is the conjugate by `σ` of the
projection to the factor of the structure map followed by its inclusion. -/
private theorem liftEquiv_factorPoint (σ : Ω ≃ₐ[K] Ω) (x : Ω ⊗[K] WeilRestriction K B H) :
    AlgHom.liftEquiv K Ω _ _ (factorPoint K B H Ω σ).ofConv x =
      σ • factorProjection K B H Ω (factorInclusion K B H Ω (σ⁻¹ • x)) := by
  induction x with
  | add x y hx hy => simp only [map_add, ScalarAut.smul_add_tensor, hx, hy]
  | tmul a w =>
    rw [ScalarAut.smul_tmul, factorInclusion_tmul, map_smul, ScalarAut.smul_smulₛₗ,
      AlgHom.liftEquiv_tmul, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    exact congrArg (a • ·) (ScalarAut.algebraTensorProductMap_eq_smul σ _)

omit [Module.Finite K B] [Module.Projective K B] [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)]
  [Algebra B Ω] [IsScalarTower K B Ω] in
private theorem map_comp_toAlgHom {W : Type*} [CommRing W] [Algebra K W] (σ : Ω ≃ₐ[K] Ω)
    (φ : B →ₐ[K] Ω) :
    (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K W)).comp
      ((IsScalarTower.toAlgHom K Ω (Ω ⊗[K] W)).comp φ) =
    (IsScalarTower.toAlgHom K Ω (Ω ⊗[K] W)).comp (σ • φ) := by
  ext b
  simp

omit [Module.Finite K B] [Module.Projective K B] [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)]
  [Algebra B Ω] [IsScalarTower K B Ω] [CommRing B] [Algebra K B] in
private theorem liftEquiv_includeRight {W : Type*} [CommRing W] [Algebra K W] :
    AlgHom.liftEquiv K Ω W _ Algebra.TensorProduct.includeRight = AlgHom.id Ω (Ω ⊗[K] W) := by
  apply (AlgHom.liftEquiv K Ω W _).symm.injective
  ext w
  simp

/-- At `σ ∘ (B → Ω)`, `factorPoint K B H Ω σ` has the component of the universal point. -/
private theorem component_factorPoint_self (σ : Ω ≃ₐ[K] Ω) (h : H) :
    component ((IsScalarTower.toAlgHom K Ω _).comp (σ • IsScalarTower.toAlgHom K B Ω))
      (factorPoint K B H Ω σ).ofConv h =
      component ((IsScalarTower.toAlgHom K Ω _).comp (σ • IsScalarTower.toAlgHom K B Ω))
      (Algebra.TensorProduct.includeRight :
        WeilRestriction K B H →ₐ[K] Ω ⊗[K] WeilRestriction K B H) h := by
  have h1 := smul_factorProjection_tmul (K := K) (B := B) σ 1 h
  rw [map_one, one_smul] at h1
  refine Eq.trans ?_ (component_eq_liftEquiv _ _ h).symm
  rw [liftEquiv_includeRight, AlgHom.id_apply, ← h1, ← map_comp_toAlgHom (B := B), factorPoint,
    ofConv_toConv, component_comp, component_extendByOne_self]
  exact ScalarAut.algebraTensorProductMap_eq_smul σ _

/-- The other components of `factorPoint K B H Ω σ` are the identity. -/
private theorem component_factorPoint_of_ne (σ : Ω ≃ₐ[K] Ω) {φ : B →ₐ[K] Ω}
    (hφ : φ ≠ σ • IsScalarTower.toAlgHom K B Ω) :
    component ((IsScalarTower.toAlgHom K Ω _).comp φ) (factorPoint K B H Ω σ).ofConv =
      viaCounit ((IsScalarTower.toAlgHom K Ω _).comp φ) := by
  obtain ⟨φ, rfl⟩ := MulAction.surjective σ φ
  ext h
  rw [← map_comp_toAlgHom, factorPoint, ofConv_toConv, component_comp,
    component_extendByOne_of_ne _ (by simpa using hφ)]
  rfl

variable [Fintype ι] {s : ι → Ω ≃ₐ[K] Ω}

/-- The universal point is the product of its factors. -/
private theorem prod_factorPoint
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω) :
    ((Finset.univ : Finset ι).toList.map fun i ↦ factorPoint K B H Ω (s i)).prod =
      toConv Algebra.TensorProduct.includeRight := by
  refine WithConv.ext (component_ext (Ω := Ω) fun φ ↦ ?_)
  obtain ⟨i, rfl⟩ := hs.2 φ
  rw [component_list_prod _ (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ i))
    fun j _ hj ↦ component_factorPoint_of_ne _ fun h ↦ hj (hs.1 h).symm]
  exact RingHom.ext (component_factorPoint_self _)

/-- **A character is the product of the pullbacks of its restrictions to the factors.** -/
theorem prod_smul_factorProjection_factorInclusion
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω)
    {x : Ω ⊗[K] WeilRestriction K B H} (hx : IsGroupLikeElem Ω x) :
    ∏ i, s i • factorProjection K B H Ω (factorInclusion K B H Ω ((s i)⁻¹ • x)) = x := by
  let e : WithConv (WeilRestriction K B H →ₐ[K] Ω ⊗[K] WeilRestriction K B H) →*
      Ω ⊗[K] WeilRestriction K B H :=
    { toFun f := AlgHom.baseChangePointsMulEquiv (K := Ω) f x
      map_one' := by
        rw [map_one, AlgHom.convOne_apply, hx.counit_eq_one, map_one]
      map_mul' f g := by
        rw [map_mul, AlgHom.convMul_apply, hx.comul_eq_tmul_self]
        simp }
  have h := congrArg e (prod_factorPoint (H := H) hs)
  rw [map_list_prod, List.map_map, Finset.prod_map_toList] at h
  refine (Finset.prod_congr rfl fun i _ ↦ (liftEquiv_factorPoint _ x).symm).trans (h.trans ?_)
  exact DFunLike.congr_fun liftEquiv_includeRight x

/-- The point `inclusionPoint` is fixed by the automorphisms of `Ω` over `B`. -/
private theorem comp_inclusionPoint (u : Ω ≃ₐ[B] Ω) :
    ((Algebra.TensorProduct.map u.toAlgHom (AlgHom.id B H)).restrictScalars K).comp
      (inclusionPoint K B H Ω) = inclusionPoint K B H Ω := by
  refine component_ext (Ω := Ω) fun φ ↦ RingHom.ext fun h ↦ ?_
  obtain ⟨φ, rfl⟩ := MulAction.surjective (u.restrictScalars K) φ
  have h1 : ((Algebra.TensorProduct.map u.toAlgHom (AlgHom.id B H)).restrictScalars K).comp
      ((IsScalarTower.toAlgHom K Ω (Ω ⊗[B] H)).comp φ) =
      (IsScalarTower.toAlgHom K Ω (Ω ⊗[B] H)).comp (u.restrictScalars K • φ) := by
    ext b
    simp
  have h2 : u.restrictScalars K • IsScalarTower.toAlgHom K B Ω = IsScalarTower.toAlgHom K B Ω :=
    AlgHom.ext u.commutes
  rw [← h1, component_comp]
  by_cases hφ : φ = IsScalarTower.toAlgHom K B Ω
  · subst hφ
    rw [h1, h2, component_inclusionPoint_self]
    simp
  · rw [h1, component_inclusionPoint_of_ne hφ, component_inclusionPoint_of_ne fun h ↦ hφ
      (MulAction.injective (u.restrictScalars K) (h.trans h2.symm)), ← h1]
    rfl

/-- The inclusion of the factor commutes with the automorphisms over `B`. -/
theorem factorInclusion_smul (u : Ω ≃ₐ[B] Ω) (x : Ω ⊗[K] WeilRestriction K B H) :
    factorInclusion K B H Ω (u.restrictScalars K • x) = u • factorInclusion K B H Ω x := by
  induction x with
  | add x y hx hy =>
    rw [map_add, ScalarAut.smul_add_tensor, ScalarAut.smul_add_tensor, map_add, hx, hy]
  | tmul a w =>
    rw [ScalarAut.smul_tmul, factorInclusion_tmul, factorInclusion_tmul, ScalarAut.smul_smulₛₗ]
    exact congrArg (u a • ·) ((DFunLike.congr_fun (comp_inclusionPoint (K := K) u) w).symm.trans
      (ScalarAut.algebraTensorProductMap_eq_smul u _))

omit [Fintype ι] in
/-- **The characters of `Res_{B/K} G` span its coordinate ring over `Ω` if the characters of `G`
do.** In particular the Weil restriction of a group of multiplicative type is of multiplicative
type. -/
theorem span_groupLike_eq_top
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω)
    (hspan : Submodule.span Ω (Set.range (GroupLike.val (R := Ω) (A := Ω ⊗[B] H))) = ⊤) :
    Submodule.span Ω
      (Set.range (GroupLike.val (R := Ω) (A := Ω ⊗[K] WeilRestriction K B H))) = ⊤ := by
  have := IsFiniteSplit.finite_algHom K Ω B
  have := Finite.of_injective _ hs.1
  let _ := Fintype.ofFinite ι
  -- products of group-like elements are group-like, so their span is a subalgebra
  let S := Algebra.adjoin Ω
    (Set.range (GroupLike.val (R := Ω) (A := Ω ⊗[K] WeilRestriction K B H)))
  have hspanS : Subalgebra.toSubmodule S =
      Submodule.span Ω (Set.range (GroupLike.val (R := Ω))) := by
    rw [Algebra.adjoin_eq_span]
    exact congrArg (fun M : Submonoid (Ω ⊗[K] WeilRestriction K B H) ↦
      Submodule.span Ω (M : Set (Ω ⊗[K] WeilRestriction K B H)))
      (MonoidHom.mrange (GroupLike.valMonoidHom (A := Ω ⊗[K] WeilRestriction K B H)
        (R := Ω))).closure_eq
  -- it contains the values of the factors of the universal point
  have hS (i : ι) (w : WeilRestriction K B H) : (factorPoint K B H Ω (s i)).ofConv w ∈ S := by
    rw [← one_smul Ω ((factorPoint K B H Ω (s i)).ofConv w), ← AlgHom.liftEquiv_tmul,
      liftEquiv_factorPoint, ← Subalgebra.mem_toSubmodule, hspanS]
    generalize factorInclusion K B H Ω ((s i)⁻¹ • 1 ⊗ₜ[K] w) = z
    induction hspan ▸ Submodule.mem_top (x := z) using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨χ, rfl⟩ := hz
      exact Submodule.subset_span
        ⟨s i • (factorProjection K B H Ω).mapGroupLike χ, by simp⟩
    | zero =>
      rw [map_zero, ← ScalarAut.semilinearMap_apply, map_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [map_add, ScalarAut.smul_add_tensor]
      exact add_mem hy hz
    | smul a z _ hz =>
      rw [map_smul, ScalarAut.smul_smulₛₗ]
      exact Submodule.smul_mem _ _ hz
  have hw : toConv Algebra.TensorProduct.includeRight ∈ MonoidHom.mrange (AlgHom.mapValue
      (H := WeilRestriction K B H) (S.val.restrictScalars K)) := by
    rw [← prod_factorPoint hs]
    refine Submonoid.list_prod_mem _ fun f hf ↦ ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
    exact (AlgHom.mem_mrange_mapValue_iff Subtype.val_injective).2 fun w ↦ ⟨⟨_, hS i w⟩, rfl⟩
  rw [← hspanS]
  refine Submodule.eq_top_iff'.2 fun x ↦ ?_
  induction x with
  | add x y hx hy => exact add_mem hx hy
  | tmul a w =>
    obtain ⟨y, hy⟩ := (AlgHom.mem_mrange_mapValue_iff Subtype.val_injective).1 hw w
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ a ?_
    exact Set.mem_of_eq_of_mem hy.symm y.property

/-- **The characters of a Weil restriction.** Let `Ω` be a field over `B` that splits `B` over `K`,
and let `s i` be automorphisms of `Ω` over `K` such that the composites `s i ∘ (B → Ω)` are the
distinct maps `B →ₐ[K] Ω`. A family `x` of characters of `G` over `Ω` gives the character
`∏ i, s i • p^*(x i)` of `Res_{B/K} G`, where `p` is the projection `factorProjection K B H Ω`.
Every character of `Res_{B/K} G` over `Ω` comes from exactly one family. -/
noncomputable def groupLikeEquiv
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω) :
    (ι → GroupLike Ω (Ω ⊗[B] H)) ≃* GroupLike Ω (Ω ⊗[K] WeilRestriction K B H) where
  toFun x := ∏ i, s i • (factorProjection K B H Ω).mapGroupLike (x i)
  invFun y i := (factorInclusion K B H Ω).mapGroupLike ((s i)⁻¹ • y)
  left_inv x := by
    funext i
    dsimp only
    rw [Finset.smul_prod', map_prod, Finset.prod_eq_single i]
    · rw [inv_smul_smul]
      exact GroupLike.val_injective (by simp [factorInclusion_factorProjection])
    · intro j _ hj
      have hj' : ((s i)⁻¹ * s j) • IsScalarTower.toAlgHom K B Ω ≠ IsScalarTower.toAlgHom K B Ω :=
        fun h ↦ hj (hs.1 (by simpa [mul_smul, inv_smul_eq_iff] using h))
      rw [smul_smul]
      refine GroupLike.val_injective ?_
      rw [BialgHom.val_mapGroupLike, ScalarAut.val_smul, BialgHom.val_mapGroupLike,
        factorInclusion_smul_factorProjection hj', (x j).isGroupLikeElem_val.counit_eq_one, map_one,
        map_one, GroupLike.val_one]
    · simp
  right_inv y := by
    refine GroupLike.val_injective ?_
    have h := prod_smul_factorProjection_factorInclusion hs y.isGroupLikeElem_val
    refine (map_prod (GroupLike.valMonoidHom Ω (Ω ⊗[K] WeilRestriction K B H)) _ _).trans ?_
    simpa using h
  map_mul' x y := by
    simp only [Pi.mul_apply, map_mul, smul_mul', Finset.prod_mul_distrib]

/-- The character of `Res_{B/K} G` attached to a family of characters of `G`. -/
theorem groupLikeEquiv_apply
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω)
    (x : ι → GroupLike Ω (Ω ⊗[B] H)) :
    groupLikeEquiv hs x = ∏ i, s i • (factorProjection K B H Ω).mapGroupLike (x i) := (rfl)

/-- The `i`-th member of the family of a character `y` of `Res_{B/K} G` is the restriction of
`(s i)⁻¹ • y` to the factor of the structure map. -/
@[simp]
theorem groupLikeEquiv_symm_apply
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω)
    (y : GroupLike Ω (Ω ⊗[K] WeilRestriction K B H)) (i : ι) :
    (groupLikeEquiv hs).symm y i = (factorInclusion K B H Ω).mapGroupLike ((s i)⁻¹ • y) := (rfl)

/-- **The Galois action on the characters of a Weil restriction is induced.** Let `σ` be an
automorphism of `Ω` over `K`. If `σ * s j = s i * u` for an automorphism `u` of `Ω` over `B`, the
`i`-th member of the family of `σ • y` is `u` applied to the `j`-th member of the family of `y`. -/
theorem groupLikeEquiv_symm_smul
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω) {σ : Ω ≃ₐ[K] Ω} {i j : ι}
    {u : Ω ≃ₐ[B] Ω} (h : σ * s j = s i * u.restrictScalars K)
    (y : GroupLike Ω (Ω ⊗[K] WeilRestriction K B H)) :
    (groupLikeEquiv hs).symm (σ • y) i = u • (groupLikeEquiv hs).symm y j := by
  have h' : (s i)⁻¹ * σ = u.restrictScalars K * (s j)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  refine GroupLike.val_injective ?_
  rw [groupLikeEquiv_symm_apply, groupLikeEquiv_symm_apply, smul_smul, h', mul_smul,
    BialgHom.val_mapGroupLike, ScalarAut.val_smul, factorInclusion_smul]
  exact ((ScalarAut.val_smul u _).trans (by rw [BialgHom.val_mapGroupLike])).symm

end Decomposition

end Split

end TauCeti.Algebra.WeilRestriction
