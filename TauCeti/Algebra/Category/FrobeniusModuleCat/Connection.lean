/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import TauCeti.RingTheory.Connection.Contraction
public import TauCeti.RingTheory.Connection.Horizontal
public import TauCeti.RingTheory.Connection.TensorProduct
public import TauCeti.RingTheory.Derivation.DifferentialEndomorphism

/-!
# Modules with a Frobenius and a connection

Let `d : A → Ω` be a derivation of a commutative ring `A`, and let `σ` be an endomorphism of `A`
with a `σ`-semilinear map `dσ : Ω → Ω` of one-forms such that `dσ (d a) = d (σ a)`
(`TauCeti.DifferentialEndomorphism`). A
*`(σ, ∇)`-module* is a module `M` with a `σ`-semilinear Frobenius `F`, whose linearization
`A ⊗_{A,σ} M → M` is an isomorphism, and a connection `∇ : M → M ⊗ Ω` such that

`∇ (F m) = (F ⊗ dσ) (∇ m)`.

If `d` is a derivation `∂` of `A` with values in `A`, as `d/dt` on the Robba ring, then `dσ` is
`a ↦ u * σ a` for an element `u`, the derivative of `σ t`. With `D = ∇_∂` the relation is
`D (F m) = u • F (D m)`.

The `(σ, ∇)`-modules form a symmetric monoidal category. The tensor product has the Frobenius
`F ⊗ F` and the connection `∇ ⊗ 1 + 1 ⊗ ∇`, and the unit is `A` with `σ` and `d`.

The definition differs from others in the literature in three points.

* The linearization is invertible over `A` itself. If `A` is an integral ring, for example the ring
  of integers of a `p`-adic ring, the objects are only the étale (unit-root) `(σ, ∇)`-modules. The
  category where the linearization is invertible after the inversion of `p` is not covered.
* The connection need not be integrable. If `Ω` has rank one, each connection is integrable. In
  higher dimension `TauCeti.ModuleConnection.IsIntegrable` is an additional condition.
* The module need not be finite or free.

## Main definitions

* `TauCeti.FrobeniusConnectionModuleCat`: the category of `(σ, ∇)`-modules.
* `TauCeti.FrobeniusConnectionModuleCat.forget`: the symmetric monoidal functor that forgets the
  connection.

## Main results

* `TauCeti.FrobeniusConnectionModuleCat.contract_frobenius`: the relation
  `D (F m) = u • F (D m)`.
* `TauCeti.FrobeniusConnectionModuleCat.connection_frobenius_eq_zero`: the Frobenius maps
  horizontal elements to horizontal elements.

## References

* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), Definition 7.1.5.
* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004), §2.5.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace TauCeti

variable {R : Type*} {A : Type u} {Ω : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω]

variable {d : Derivation R A Ω}

/-- A **`(σ, ∇)`-module**: a linearized Frobenius module `M` over `(A, σ)` with a connection `∇`
such that `∇ (F m) = (F ⊗ dσ) (∇ m)`. The linearization is invertible over `A`, so for an integral
ring `A` this is an étale `(σ, ∇)`-module. The connection need not be integrable. -/
structure FrobeniusConnectionModuleCat (φ : DifferentialEndomorphism d) extends
    FrobeniusModuleCat φ.ringHom where
  /-- The connection `∇` of a `(σ, ∇)`-module. -/
  connection : ModuleConnection d carrier
  /-- The Frobenius is horizontal along `dσ`. -/
  isSemilinearHorizontal_frobenius : connection.IsSemilinearHorizontal connection φ.formMap
    toFrobeniusModuleCat.frobenius

namespace FrobeniusConnectionModuleCat

variable {φ : DifferentialEndomorphism d}

/-- A morphism of `(σ, ∇)`-modules: a morphism of Frobenius modules that is horizontal. -/
@[ext]
structure Hom (M N : FrobeniusConnectionModuleCat φ) where
  /-- The underlying morphism of Frobenius modules. -/
  hom : M.toFrobeniusModuleCat ⟶ N.toFrobeniusModuleCat
  /-- The underlying linear map is horizontal. -/
  isHorizontal : M.connection.IsHorizontal N.connection hom.hom.f.hom

noncomputable instance : Category (FrobeniusConnectionModuleCat φ) where
  Hom := Hom
  id M := ⟨𝟙 _, M.connection.isHorizontal_id⟩
  comp f g := ⟨f.hom ≫ g.hom, g.isHorizontal.comp f.isHorizontal⟩

@[ext]
theorem hom_ext {M N : FrobeniusConnectionModuleCat φ} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem id_hom (M : FrobeniusConnectionModuleCat φ) : (𝟙 M : M ⟶ M).hom = 𝟙 _ :=
  (rfl)

@[simp, reassoc]
theorem comp_hom {M N P : FrobeniusConnectionModuleCat φ} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  (rfl)

/-- An isomorphism of `(σ, ∇)`-modules from a horizontal isomorphism of Frobenius modules. -/
noncomputable def isoMk {M N : FrobeniusConnectionModuleCat φ}
    (e : M.toFrobeniusModuleCat ≅ N.toFrobeniusModuleCat)
    (h : M.connection.IsHorizontal N.connection e.hom.hom.f.hom) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv,
    ModuleConnection.IsHorizontal.symm (e := ((FrobeniusModuleCat.forget _).mapIso e).toLinearEquiv)
      h⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp]
theorem isoMk_hom_hom {M N : FrobeniusConnectionModuleCat φ}
    (e : M.toFrobeniusModuleCat ≅ N.toFrobeniusModuleCat) (h) : (isoMk e h).hom.hom = e.hom :=
  (rfl)

@[simp]
theorem isoMk_inv_hom {M N : FrobeniusConnectionModuleCat φ}
    (e : M.toFrobeniusModuleCat ≅ N.toFrobeniusModuleCat) (h) : (isoMk e h).inv.hom = e.inv :=
  (rfl)

variable (φ) in
/-- The functor that forgets the connection. -/
@[expose, simps]
noncomputable def forget : FrobeniusConnectionModuleCat φ ⥤ FrobeniusModuleCat φ.ringHom where
  obj M := M.toFrobeniusModuleCat
  map f := f.hom

instance : (forget φ).Faithful where
  map_injective h := hom_ext h

instance : (forget φ).ReflectsIsomorphisms where
  reflects f hf :=
    (isoMk (@asIso _ _ _ _ ((forget φ).map f) hf) f.isHorizontal).isIso_hom

/-- A morphism commutes with the connections: `∇ (f m) = (f ⊗ 1) (∇ m)`. -/
theorem connection_map {M N : FrobeniusConnectionModuleCat φ} (f : M ⟶ N) (m : M.carrier) :
    N.connection (f.hom.hom.f m) = f.hom.hom.f.hom.rTensor Ω (M.connection m) :=
  (ModuleConnection.isHorizontal_iff _ _ _).mp f.isHorizontal m

section Relation

variable (M : FrobeniusConnectionModuleCat φ)

/-- The relation `∇ (F m) = (F ⊗ dσ) (∇ m)`. -/
theorem connection_frobenius (m : M.carrier) :
    M.connection (M.frobenius m) = TensorProduct.map M.frobenius φ.formMap (M.connection m) :=
  (ModuleConnection.isSemilinearHorizontal_iff _ _ _ _).mp M.isSemilinearHorizontal_frobenius m

/-- The Frobenius maps horizontal elements to horizontal elements. -/
theorem connection_frobenius_eq_zero {m : M.carrier} (hm : M.connection m = 0) :
    M.connection (M.frobenius m) = 0 :=
  M.isSemilinearHorizontal_frobenius.apply_eq_zero hm

/-- Let `ψ` be a linear form on `Ω` with `ψ (dσ ω) = u * σ (ψ ω)`. Then `D = ∇_ψ` satisfies
`D (F m) = u • F (D m)`. For `D = ∇_{d/dt}` the element `u` is the derivative of `σ t`. -/
theorem contract_frobenius [Module R M.carrier] [IsScalarTower R A M.carrier] {ψ : Ω →ₗ[A] A}
    {u : A} (hψ : ∀ ω, ψ (φ.formMap ω) = u * φ.ringHom (ψ ω)) (m : M.carrier) :
    M.connection.contract ψ (M.frobenius m) = u • M.frobenius (M.connection.contract ψ m) :=
  M.isSemilinearHorizontal_frobenius.contract hψ m

end Relation

section Monoidal

/-- The tensor product of `(σ, ∇)`-modules, with the connection `∇ ⊗ 1 + 1 ⊗ ∇`. -/
@[expose] noncomputable def tensorObj (M N : FrobeniusConnectionModuleCat φ) :
    FrobeniusConnectionModuleCat φ where
  toFrobeniusModuleCat := M.toFrobeniusModuleCat ⊗ N.toFrobeniusModuleCat
  connection := M.connection.tensor N.connection
  isSemilinearHorizontal_frobenius := by
    rw [FrobeniusModuleCat.tensor_frobenius]
    exact M.isSemilinearHorizontal_frobenius.map N.isSemilinearHorizontal_frobenius

variable (φ) in
/-- The unit `(σ, ∇)`-module: the ring `A` with the Frobenius `σ` and the connection `d`. -/
@[expose] noncomputable def tensorUnit : FrobeniusConnectionModuleCat φ where
  toFrobeniusModuleCat := 𝟙_ _
  connection := d.moduleConnection
  isSemilinearHorizontal_frobenius := by
    have h : (𝟙_ (FrobeniusModuleCat φ.ringHom)).frobenius =
        (φ.ringHom.toSemilinearMap : A →ₛₗ[φ.ringHom] A) :=
      LinearMap.ext (FrobeniusModuleCat.tensorUnit_frobenius_apply (σ := φ.ringHom))
    rw [h]
    exact (ModuleConnection.isSemilinearHorizontal_moduleConnection_iff _).mpr φ.formMap_d

noncomputable instance : MonoidalCategoryStruct (FrobeniusConnectionModuleCat φ) where
  tensorObj := tensorObj
  whiskerLeft M _ _ g := ⟨M.toFrobeniusModuleCat ◁ g.hom, by
    rw [FrobeniusModuleCat.whiskerLeft_hom_f]
    exact M.connection.isHorizontal_id.map g.isHorizontal⟩
  whiskerRight f N := ⟨f.hom ▷ N.toFrobeniusModuleCat, by
    rw [FrobeniusModuleCat.whiskerRight_hom_f]
    exact f.isHorizontal.map N.connection.isHorizontal_id⟩
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, by
    rw [FrobeniusModuleCat.tensorHom_hom_f]
    exact f.isHorizontal.map g.isHorizontal⟩
  tensorUnit := tensorUnit φ
  associator M N P := isoMk (α_ _ _ _) (by
    rw [FrobeniusModuleCat.associator_hom_hom_f]
    exact M.connection.isHorizontal_tensor_assoc N.connection P.connection)
  leftUnitor M := isoMk (λ_ _) (by
    rw [FrobeniusModuleCat.leftUnitor_hom_hom_f]
    exact M.connection.isHorizontal_tensor_lid)
  rightUnitor M := isoMk (ρ_ _) (by
    rw [FrobeniusModuleCat.rightUnitor_hom_hom_f]
    exact M.connection.isHorizontal_tensor_rid)

@[simp]
theorem tensor_toFrobeniusModuleCat (M N : FrobeniusConnectionModuleCat φ) :
    (M ⊗ N).toFrobeniusModuleCat = M.toFrobeniusModuleCat ⊗ N.toFrobeniusModuleCat :=
  (rfl)

@[simp]
theorem tensorUnit_toFrobeniusModuleCat :
    (𝟙_ (FrobeniusConnectionModuleCat φ)).toFrobeniusModuleCat = 𝟙_ _ :=
  (rfl)

@[simp]
theorem tensorHom_hom {M M' N N' : FrobeniusConnectionModuleCat φ} (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom :=
  (rfl)

@[simp]
theorem whiskerLeft_hom (M : FrobeniusConnectionModuleCat φ) {N N' : FrobeniusConnectionModuleCat φ}
    (g : N ⟶ N') : (M ◁ g).hom = M.toFrobeniusModuleCat ◁ g.hom :=
  (rfl)

@[simp]
theorem whiskerRight_hom {M M' : FrobeniusConnectionModuleCat φ} (f : M ⟶ M')
    (N : FrobeniusConnectionModuleCat φ) : (f ▷ N).hom = f.hom ▷ N.toFrobeniusModuleCat :=
  (rfl)

@[simp]
theorem associator_hom_hom (M N P : FrobeniusConnectionModuleCat φ) :
    (α_ M N P).hom.hom =
      (α_ M.toFrobeniusModuleCat N.toFrobeniusModuleCat P.toFrobeniusModuleCat).hom :=
  (rfl)

@[simp]
theorem associator_inv_hom (M N P : FrobeniusConnectionModuleCat φ) :
    (α_ M N P).inv.hom =
      (α_ M.toFrobeniusModuleCat N.toFrobeniusModuleCat P.toFrobeniusModuleCat).inv :=
  (rfl)

@[simp]
theorem leftUnitor_hom_hom (M : FrobeniusConnectionModuleCat φ) :
    (λ_ M).hom.hom = (λ_ M.toFrobeniusModuleCat).hom :=
  (rfl)

@[simp]
theorem leftUnitor_inv_hom (M : FrobeniusConnectionModuleCat φ) :
    (λ_ M).inv.hom = (λ_ M.toFrobeniusModuleCat).inv :=
  (rfl)

@[simp]
theorem rightUnitor_hom_hom (M : FrobeniusConnectionModuleCat φ) :
    (ρ_ M).hom.hom = (ρ_ M.toFrobeniusModuleCat).hom :=
  (rfl)

@[simp]
theorem rightUnitor_inv_hom (M : FrobeniusConnectionModuleCat φ) :
    (ρ_ M).inv.hom = (ρ_ M.toFrobeniusModuleCat).inv :=
  (rfl)

/-- The connection of a tensor product is the tensor product of the connections. -/
theorem tensor_connection (M N : FrobeniusConnectionModuleCat φ) :
    (M ⊗ N).connection = M.connection.tensor N.connection :=
  (rfl)

/-- The connection of the unit is the derivation `d`. -/
theorem tensorUnit_connection :
    (𝟙_ (FrobeniusConnectionModuleCat φ)).connection = d.moduleConnection :=
  (rfl)

/-- The connection of a tensor product on `m ⊗ n` is `∇ m ⊗ n + m ⊗ ∇ n`. -/
@[simp]
theorem tensor_connection_tmul (M N : FrobeniusConnectionModuleCat φ) (m : M.carrier)
    (n : N.carrier) :
    (M ⊗ N).connection (m ⊗ₜ n) =
      ((TensorProduct.mk A M.carrier N.carrier).flip n).rTensor Ω (M.connection m) +
        (TensorProduct.mk A M.carrier N.carrier m).rTensor Ω (N.connection n) :=
  ModuleConnection.tensor_tmul M.connection N.connection m n

/-- The connection of the unit on `a` is `1 ⊗ d a`. -/
@[simp]
theorem tensorUnit_connection_apply (a : A) :
    (𝟙_ (FrobeniusConnectionModuleCat φ)).connection a = (1 : A) ⊗ₜ[A] d a :=
  d.moduleConnection_apply a

variable (φ) in
/-- The functor that forgets the connection preserves the tensor product, the unit and the
structure isomorphisms on the nose. -/
noncomputable def forgetInducingFunctorData : Monoidal.InducingFunctorData (forget φ) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  -- The identity comparison isomorphisms are typed only up to unfolding `forget` and `tensorObj`.
  -- Each `change` writes them as identities of tensor products of Frobenius modules.
  whiskerLeft_eq M _ N f := by
    change M.toFrobeniusModuleCat ◁ f.hom = (Iso.refl _).inv ≫ (_ ◁ f.hom) ≫
      (Iso.refl (M.toFrobeniusModuleCat ⊗ N.toFrobeniusModuleCat)).hom
    simp
  whiskerRight_eq {_ M} f N := by
    change f.hom ▷ N.toFrobeniusModuleCat = (Iso.refl _).inv ≫ (f.hom ▷ _) ≫
      (Iso.refl (M.toFrobeniusModuleCat ⊗ N.toFrobeniusModuleCat)).hom
    simp
  tensorHom_eq {_ M _ N} f g := by
    change f.hom ⊗ₘ g.hom = (Iso.refl _).inv ≫ (f.hom ⊗ₘ g.hom) ≫
      (Iso.refl (M.toFrobeniusModuleCat ⊗ N.toFrobeniusModuleCat)).hom
    simp
  associator_eq M N P := by
    let X := M.toFrobeniusModuleCat
    let Y := N.toFrobeniusModuleCat
    let Z := P.toFrobeniusModuleCat
    change (α_ X Y Z).hom = (((Iso.refl _).symm ≪≫ ((Iso.refl (X ⊗ Y)).symm ⊗ᵢ .refl Z)) ≪≫
      α_ X Y Z ≪≫ ((.refl X ⊗ᵢ Iso.refl (Y ⊗ Z)) ≪≫ Iso.refl (X ⊗ Y ⊗ Z))).hom
    simp
  leftUnitor_eq M := by
    change (λ_ M.toFrobeniusModuleCat).hom =
      (((Iso.refl _).symm ≪≫ ((Iso.refl (𝟙_ _)).symm ⊗ᵢ .refl _)) ≪≫ λ_ _).hom
    simp
  rightUnitor_eq M := by
    change (ρ_ M.toFrobeniusModuleCat).hom =
      (((Iso.refl _).symm ≪≫ (.refl _ ⊗ᵢ (Iso.refl (𝟙_ _)).symm)) ≪≫ ρ_ _).hom
    simp

/-- The `(σ, ∇)`-modules form a monoidal category. -/
noncomputable instance : MonoidalCategory (FrobeniusConnectionModuleCat φ) :=
  Monoidal.induced (forget φ) (forgetInducingFunctorData φ)

/-- The functor that forgets the connection is monoidal. -/
noncomputable instance : (forget φ).Monoidal :=
  Monoidal.fromInducedMonoidal (forget φ) (forgetInducingFunctorData φ)

@[simp]
theorem forget_ε : Functor.LaxMonoidal.ε (forget φ) = 𝟙 (𝟙_ _) :=
  (rfl)

@[simp]
theorem forget_η : Functor.OplaxMonoidal.η (forget φ) = 𝟙 (𝟙_ _) :=
  (rfl)

@[simp]
theorem forget_μ (M N : FrobeniusConnectionModuleCat φ) :
    Functor.LaxMonoidal.μ (forget φ) M N =
      𝟙 (M.toFrobeniusModuleCat ⊗ N.toFrobeniusModuleCat) :=
  (rfl)

@[simp]
theorem forget_δ (M N : FrobeniusConnectionModuleCat φ) :
    Functor.OplaxMonoidal.δ (forget φ) M N =
      𝟙 (M.toFrobeniusModuleCat ⊗ N.toFrobeniusModuleCat) :=
  (rfl)

/-- The swap `m ⊗ n ↦ n ⊗ m` as an isomorphism of `(σ, ∇)`-modules. -/
private noncomputable def braidingIso (M N : FrobeniusConnectionModuleCat φ) : M ⊗ N ≅ N ⊗ M :=
  isoMk (β_ M.toFrobeniusModuleCat N.toFrobeniusModuleCat) (by
    rw [FrobeniusModuleCat.braiding_hom_hom_f]
    exact M.connection.isHorizontal_tensor_comm N.connection)

/-- The functor that forgets the connection sends `braidingIso` to the braiding of Frobenius
modules. -/
private theorem μ_comp_map_braidingIso (M N : FrobeniusConnectionModuleCat φ) :
    Functor.LaxMonoidal.μ (forget φ) M N ≫ (forget φ).map (braidingIso M N).hom =
      (β_ ((forget φ).obj M) ((forget φ).obj N)).hom ≫ Functor.LaxMonoidal.μ (forget φ) N M := by
  -- `forget φ` sends `M ⊗ N` to the tensor product of Frobenius modules by definition.
  rw [forget_μ, forget_μ]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The `(σ, ∇)`-modules form a braided category, with the symmetry `m ⊗ n ↦ n ⊗ m`. -/
@[no_expose] noncomputable instance : BraidedCategory (FrobeniusConnectionModuleCat φ) :=
  .ofFaithful (forget φ) braidingIso μ_comp_map_braidingIso

@[simp]
theorem braiding_hom_hom (M N : FrobeniusConnectionModuleCat φ) :
    (β_ M N).hom.hom = (β_ M.toFrobeniusModuleCat N.toFrobeniusModuleCat).hom :=
  (rfl)

@[simp]
theorem braiding_inv_hom (M N : FrobeniusConnectionModuleCat φ) :
    (β_ M N).inv.hom = (β_ M.toFrobeniusModuleCat N.toFrobeniusModuleCat).inv :=
  (rfl)

/-- The functor that forgets the connection is braided. -/
noncomputable instance : (forget φ).Braided where
  braided M N := by exact μ_comp_map_braidingIso M N

/-- The `(σ, ∇)`-modules form a symmetric monoidal category. -/
noncomputable instance : SymmetricCategory (FrobeniusConnectionModuleCat φ) :=
  .ofFaithful (forget φ)

end Monoidal

end FrobeniusConnectionModuleCat

end TauCeti
