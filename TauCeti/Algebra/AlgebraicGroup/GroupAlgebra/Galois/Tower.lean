/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Hopf

/-!
# Descended group algebras along a tower of fields

Let `K'/K/k` be a tower of fields with `K/k` normal. Let `M` and `N` carry actions of
`Gal(K/k)` and `Gal(K'/k)`, and let `f : M → N` be equivariant along the restriction map
`Gal(K'/k) → Gal(K/k)`. Then `a X^m ↦ a X^{f m}` sends the invariants of `K[M]` to the
invariants of `K'[N]`. For finite Galois extensions this is a morphism of bialgebras.

It is bijective when `f` is bijective. In particular, the descended Hopf algebra does not
change when the splitting field is enlarged.

For a single field `L`, see `Representation.IntertwiningMap.groupAlgebraInvariantsBialgHom`.

## Main declarations

* `Representation.IntertwiningMap.groupAlgebraInvariantsTowerAlgHom`: the map of invariant
  algebras.
* `Representation.IntertwiningMap.groupAlgebraInvariantsTowerAlgHom_bijective`.
* `Representation.IntertwiningMap.groupAlgebraInvariantsTowerBialgHom`: the map of bialgebras.
* `Representation.groupAlgebraInvariantsTowerBialgEquiv`: enlarging the splitting field.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23.
-/

public section

open scoped TensorProduct

open TauCeti.GaloisDescent

variable {k K K' M N : Type*} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [AddCommGroup M] [AddCommGroup N] [Normal k K]

namespace Representation.IntertwiningMap

variable {rho : Representation ℤ (K ≃ₐ[k] K) M} {rho' : Representation ℤ (K' ≃ₐ[k] K') N}

/-- The map `a X^m ↦ a X^{f m}` of split group algebras. -/
private noncomputable def towerSplit
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho') :
    MonoidAlgebra K (Multiplicative M) →ₐ[K] MonoidAlgebra K' (Multiplicative N) :=
  (MonoidAlgebra.mapDomainAlgHom K K' f.toLinearMap.toAddMonoidHom.toMultiplicative).comp
    (MonoidAlgebra.mapAlgHom (Multiplicative M) (Algebra.ofId K K'))

/-- The split map on a monomial. -/
private theorem towerSplit_single
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho')
    (m : Multiplicative M) (a : K) :
    towerSplit f (MonoidAlgebra.single m a) =
      MonoidAlgebra.single (.ofAdd (f m.toAdd)) (algebraMap K K' a) := by
  simp [towerSplit, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

/-- The split map is injective if the exponent map is. -/
private theorem towerSplit_injective
    {f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho'}
    (hf : Function.Injective f) : Function.Injective (towerSplit f) :=
  (MonoidAlgebra.mapDomain_injective (R := K')
      (f := f.toLinearMap.toAddMonoidHom.toMultiplicative) hf).comp
    (MonoidAlgebra.map_injective _ (algebraMap K K').injective)

/-- The split map commutes with the Galois actions along the restriction map. -/
private theorem towerSplit_action
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho')
    (σ : K' ≃ₐ[k] K') (x : MonoidAlgebra K (Multiplicative M)) :
    towerSplit f (groupAlgebraAction rho (AlgEquiv.restrictNormalHom K σ) x) =
      groupAlgebraAction rho' σ (towerSplit f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a =>
    have hm : f (rho (AlgEquiv.restrictNormalHom K σ) m.toAdd) = rho' σ (f m.toAdd) :=
      IntertwiningMap.isIntertwining _ _ f σ m.toAdd
    have ha : algebraMap K K' (AlgEquiv.restrictNormalHom K σ a) = σ (algebraMap K K' a) :=
      AlgEquiv.restrictNormal_commutes σ K a
    simp only [groupAlgebraAction_single, towerSplit_single, toAdd_ofAdd, hm, ha]

/-- The map `a ⊗ b ↦ φ a ⊗ φ b` of tensor squares, for the split map `φ`. -/
private noncomputable def towerTensor
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho') :
    MonoidAlgebra K (Multiplicative M) ⊗[K] MonoidAlgebra K (Multiplicative M) →ₗ[K]
      MonoidAlgebra K' (Multiplicative N) ⊗[K'] MonoidAlgebra K' (Multiplicative N) :=
  TensorProduct.lift (((TensorProduct.mk K' (MonoidAlgebra K' (Multiplicative N))
    (MonoidAlgebra K' (Multiplicative N))).restrictScalars₁₂ K K).compl₁₂
      (towerSplit f).toLinearMap (towerSplit f).toLinearMap)

/-- The map of tensor squares on a pure tensor. -/
private theorem towerTensor_tmul
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho')
    (a b : MonoidAlgebra K (Multiplicative M)) :
    towerTensor f (a ⊗ₜ b) = towerSplit f a ⊗ₜ towerSplit f b := by
  simp [towerTensor]

/-- The split map commutes with comultiplication. -/
private theorem towerSplit_comul
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho')
    (y : MonoidAlgebra K (Multiplicative M)) :
    Coalgebra.comul (R := K') (towerSplit f y) =
      towerTensor f (Coalgebra.comul (R := K) y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | single m a =>
    simp [towerSplit_single, towerTensor_tmul]

/-- An equivariant map of exponent groups along a tower induces a map of invariant algebras. -/
noncomputable def groupAlgebraInvariantsTowerAlgHom
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho') :
    groupAlgebraInvariants rho →ₐ[k] groupAlgebraInvariants rho' :=
  (((towerSplit f).restrictScalars k).comp (groupAlgebraInvariants rho).val).codRestrict _
    fun x ↦ (mem_groupAlgebraInvariants_iff rho' _).2 fun σ ↦ by
      rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Subalgebra.coe_val,
        ← towerSplit_action, (mem_groupAlgebraInvariants_iff rho _).1 x.property]

/-- The map along a tower extends coefficients and then maps the exponents. -/
@[simp]
theorem coe_groupAlgebraInvariantsTowerAlgHom
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho')
    (x : groupAlgebraInvariants rho) :
    (groupAlgebraInvariantsTowerAlgHom f x : MonoidAlgebra K' (Multiplicative N)) =
      MonoidAlgebra.mapDomainAlgHom K K' f.toLinearMap.toAddMonoidHom.toMultiplicative
        (MonoidAlgebra.mapAlgHom (Multiplicative M) (Algebra.ofId K K')
          (x : MonoidAlgebra K (Multiplicative M))) := (rfl)

/-- The map of invariant algebras along a tower is injective if the exponent map is. -/
theorem groupAlgebraInvariantsTowerAlgHom_injective
    {f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho'}
    (hf : Function.Injective f) : Function.Injective (groupAlgebraInvariantsTowerAlgHom f) :=
  fun _ _ h ↦ Subtype.val_injective (towerSplit_injective hf (congrArg Subtype.val h :))

/-- The coefficients of an invariant element over `K'` lie in `K` if `f` is surjective:
they are fixed by `Gal(K'/K)`, which acts trivially on the exponents. -/
private theorem coeff_mem_range_algebraMap [IsGalois k K']
    {f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho'}
    (hf : Function.Surjective f) (z : groupAlgebraInvariants rho') (n : Multiplicative N) :
    (z : MonoidAlgebra K' (Multiplicative N)).coeff n ∈ Set.range (algebraMap K K') := by
  have : IsGalois K K' := IsGalois.tower_top_of_isGalois k K K'
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ ?_
  obtain ⟨m, hm⟩ := hf n.toAdd
  have hres : AlgEquiv.restrictNormalHom K (σ.restrictScalars k)⁻¹ = 1 := by
    rw [map_inv, inv_eq_one]
    exact AlgEquiv.ext fun a ↦ (algebraMap K K').injective <|
      (AlgEquiv.restrictNormal_commutes (σ.restrictScalars k) K a).trans (σ.commutes a)
  have hn : rho' (σ.restrictScalars k)⁻¹ n.toAdd = n.toAdd := by
    rw [← hm]
    refine (IntertwiningMap.isIntertwining _ _ f (σ.restrictScalars k)⁻¹ m).symm.trans
      (congrArg f ?_)
    rw [MonoidHom.comp_apply, hres, map_one, one_apply_eq_self]
  simpa only [hn, ofAdd_toAdd, AlgEquiv.restrictScalars_apply] using
    (mem_groupAlgebraInvariants_iff_coeff rho' _).1 z.property (σ.restrictScalars k) n

/-- The map of invariant algebras along a tower is bijective if the exponent map is. -/
theorem groupAlgebraInvariantsTowerAlgHom_bijective [IsGalois k K']
    {f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho'}
    (hf : Function.Bijective f) : Function.Bijective (groupAlgebraInvariantsTowerAlgHom f) := by
  refine ⟨groupAlgebraInvariantsTowerAlgHom_injective hf.injective, fun z ↦ ?_⟩
  have hrange : (z : MonoidAlgebra K' (Multiplicative N)) ∈ (towerSplit f).range := by
    rw [← MonoidAlgebra.sum_coeff_single (z : MonoidAlgebra K' (Multiplicative N))]
    refine sum_mem fun n _ ↦ ?_
    obtain ⟨m, hm⟩ := hf.surjective n.toAdd
    obtain ⟨a, ha⟩ := coeff_mem_range_algebraMap hf.surjective z n
    refine ⟨MonoidAlgebra.single (.ofAdd m) a, ?_⟩
    simp [towerSplit_single, hm, ha]
  obtain ⟨y, hy⟩ := (AlgHom.mem_range _).1 hrange
  refine ⟨⟨y, (mem_groupAlgebraInvariants_iff rho _).2 fun τ ↦ ?_⟩, Subtype.val_injective hy⟩
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := K) K' τ
  apply towerSplit_injective hf.injective
  rw [towerSplit_action, hy, (mem_groupAlgebraInvariants_iff rho' _).1 z.property]

variable [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional k K'] [IsGalois k K']

/-- The map of invariant algebras preserves the counit. -/
private theorem towerMap_counit
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho') :
    (Bialgebra.counitAlgHom k (groupAlgebraInvariants rho')).comp
        (groupAlgebraInvariantsTowerAlgHom f) =
      Bialgebra.counitAlgHom k (groupAlgebraInvariants rho) := by
  have h (y : MonoidAlgebra K (Multiplicative M)) :
      Coalgebra.counit (R := K') (towerSplit f y) =
        algebraMap K K' (Coalgebra.counit (R := K) y) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | single m a => simp [towerSplit_single]
  ext x
  apply FaithfulSMul.algebraMap_injective k K'
  have hx : (groupAlgebraInvariantsTowerAlgHom f x : MonoidAlgebra K' (Multiplicative N)) =
      towerSplit f x := rfl
  simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_groupAlgebraInvariants]
  rw [algebraMap_groupAlgebraInvariantsCounit, hx, h, IsScalarTower.algebraMap_apply k K K',
    algebraMap_groupAlgebraInvariantsCounit]

/-- The map of invariant tensor squares is the split one. -/
private theorem towerMap_tensor
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho')
    (t : groupAlgebraInvariants rho ⊗[k] groupAlgebraInvariants rho) :
    (groupAlgebraInvariantsTensorEquiv rho'
        (Algebra.TensorProduct.map (groupAlgebraInvariantsTowerAlgHom f)
          (groupAlgebraInvariantsTowerAlgHom f) t) :
      MonoidAlgebra K' (Multiplicative N) ⊗[K'] MonoidAlgebra K' (Multiplicative N)) =
    towerTensor f (groupAlgebraInvariantsTensorEquiv rho t :
      MonoidAlgebra K (Multiplicative M) ⊗[K] MonoidAlgebra K (Multiplicative M)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [Algebra.TensorProduct.map_tmul, groupAlgebraInvariantsTensorEquiv_tmul,
      towerTensor_tmul]
    rfl
  | add x y hx hy => simp only [map_add, AddMemClass.coe_add, hx, hy]

/-- The map of invariant algebras preserves the comultiplication. -/
private theorem towerMap_comul
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho') :
    (Algebra.TensorProduct.map (groupAlgebraInvariantsTowerAlgHom f)
        (groupAlgebraInvariantsTowerAlgHom f)).comp
      (Bialgebra.comulAlgHom k (groupAlgebraInvariants rho)) =
    (Bialgebra.comulAlgHom k (groupAlgebraInvariants rho')).comp
      (groupAlgebraInvariantsTowerAlgHom f) := by
  ext x
  apply (groupAlgebraInvariantsTensorEquiv rho').injective
  apply Subtype.val_injective
  have hx : (groupAlgebraInvariantsTowerAlgHom f x : MonoidAlgebra K' (Multiplicative N)) =
      towerSplit f x := rfl
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, towerMap_tensor,
    groupAlgebraInvariantsTensorEquiv_comul, groupAlgebraInvariantsComul_apply, hx,
    towerSplit_comul]

/-- For finite Galois extensions, the map of invariant algebras along a tower is a morphism
of bialgebras. -/
noncomputable def groupAlgebraInvariantsTowerBialgHom
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho') :
    groupAlgebraInvariants rho →ₐc[k] groupAlgebraInvariants rho' :=
  BialgHom.ofAlgHom (groupAlgebraInvariantsTowerAlgHom f) (towerMap_counit f) (towerMap_comul f)

/-- The algebra homomorphism underlying the bialgebra morphism along a tower. -/
@[simp]
theorem groupAlgebraInvariantsTowerBialgHom_toAlgHom
    (f : IntertwiningMap (rho.comp (AlgEquiv.restrictNormalHom K)) rho') :
    (groupAlgebraInvariantsTowerBialgHom f).toAlgHom = groupAlgebraInvariantsTowerAlgHom f :=
  (rfl)

end Representation.IntertwiningMap

namespace Representation

variable [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional k K'] [IsGalois k K']

/-- **Enlarging the splitting field does not change the descended Hopf algebra.** If `Gal(K'/k)`
acts on `M` through `Gal(K/k)`, then the invariants of `K[M]` and of `K'[M]` are isomorphic. -/
noncomputable def groupAlgebraInvariantsTowerBialgEquiv
    (rho : Representation ℤ (K ≃ₐ[k] K) M) :
    groupAlgebraInvariants rho ≃ₐc[k]
      groupAlgebraInvariants (rho.comp (AlgEquiv.restrictNormalHom (K₁ := K') K)) :=
  BialgEquiv.ofBijective
    (IntertwiningMap.groupAlgebraInvariantsTowerBialgHom (IntertwiningMap.id _))
    (IntertwiningMap.groupAlgebraInvariantsTowerAlgHom_bijective Function.bijective_id)

/-- The isomorphism for a larger splitting field extends the coefficients. -/
@[simp]
theorem coe_groupAlgebraInvariantsTowerBialgEquiv
    (rho : Representation ℤ (K ≃ₐ[k] K) M) (x : groupAlgebraInvariants rho) :
    (groupAlgebraInvariantsTowerBialgEquiv (K' := K') rho x :
        MonoidAlgebra K' (Multiplicative M)) =
      MonoidAlgebra.mapAlgHom (Multiplicative M) (Algebra.ofId K K')
        (x : MonoidAlgebra K (Multiplicative M)) := by
  have h : AddMonoidHom.toMultiplicative
      (IntertwiningMap.id (rho.comp (AlgEquiv.restrictNormalHom (K₁ := K') K))
        ).toLinearMap.toAddMonoidHom = MonoidHom.id (Multiplicative M) := by
    ext m
    simp
  refine (IntertwiningMap.coe_groupAlgebraInvariantsTowerAlgHom _ x).trans ?_
  rw [h, MonoidAlgebra.mapDomainAlgHom_id, AlgHom.id_apply]

end Representation
