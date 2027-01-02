/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import TauCeti.Algebra.Ring.Hom
import TauCeti.CategoryTheory.Equivalence.FullSubcategory

/-!
# Reversal of difference modules

Let `σ` be an automorphism of a commutative ring `R`. A difference module over `(R, σ)` has a
bijective `σ`-semilinear operator `Φ`, whose inverse is `σ⁻¹`-semilinear. *Reversal* sends
`(M, Φ)` to the difference module `(M, Φ⁻¹)` over `(R, σ⁻¹)` and acts identically on horizontal
maps, since a map commuting with `Φ` commutes with `Φ⁻¹`. For the `q`-shift `f(z) ↦ f(qz)` it
exchanges `q` and `q⁻¹`, which is how a system at `z = ∞` is brought into the local form used
at `z = 0`.

Reversal is an equivalence of categories, whose inverse is the reversal for `σ⁻¹`; in particular
it is exact. It is additive and braided monoidal with identity comparison maps, and it commutes with
base change along a ring morphism intertwining the automorphisms. In a finite basis it sends the
system matrix `A` to `σ⁻¹(A)⁻¹`: if `Φ` acts on coordinates by `v ↦ A⁻¹ σ(v)`, then `Φ⁻¹` acts by
`v ↦ σ⁻¹(A) σ⁻¹(v)`.

## Main definitions

* `TauCeti.FrobeniusModuleCat.reverse σ`: reversal, a functor from difference modules over
  `(R, σ)` to difference modules over `(R, σ⁻¹)`, with `Functor.Monoidal` and
  `Functor.Braided` instances.
* `TauCeti.FrobeniusModuleCat.reverseEquivalence σ`: reversal as a monoidal equivalence, with
  inverse the reversal for `σ⁻¹`.
* `TauCeti.FrobeniusModuleCat.reverseFiniteProjective σ` and
  `TauCeti.FrobeniusModuleCat.reverseFiniteProjectiveInverse σ`: the reversals for `σ` and `σ⁻¹`
  restricted to finite projective modules. They are braided monoidal, and mutually inverse through
  a monoidal equivalence (`TauCeti.FrobeniusModuleCat.reverseFiniteProjectiveEquivalence σ`).
* `TauCeti.FrobeniusModuleCat.reverseReverseIso`: reversing twice gives back the original module.
* `TauCeti.FrobeniusModuleCat.extendScalarsCompReverseIso`: reversal commutes with base change.

## Main results

* `TauCeti.FrobeniusModuleCat.reverse_frobenius_apply`: the operator of the reversal is `Φ⁻¹`.
* `TauCeti.FrobeniusModuleCat.isFiniteProjective_reverse_obj_iff`: reversal preserves and reflects
  finite projective modules.
* `TauCeti.FrobeniusModuleCat.systemMatrix_reverse`: the system matrix of the reversal is
  `σ⁻¹(A)⁻¹`.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ENS 36 (2003), §1.1.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), §2.1.1.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {R : Type u} [CommRing R] {σ : R ≃+* R}

section Reverse

/-- The inverse operator `Φ⁻¹` of a difference module has invertible linearization. Instance
search does not find this from the general instance for semilinear equivalences: `Φ⁻¹` carries the
inverse pair `(σ⁻¹, σ)`, while that instance expects `(σ⁻¹, σ⁻¹⁻¹)`. -/
instance (M : FrobeniusModuleCat (σ : R →+* R)) :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap (σ.symm : R →+* R) M.carrier
      M.carrier).symm M.frobeniusEquiv.symm.toLinearMap) :=
  ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap σ.symm M.frobeniusEquiv.symm

variable (σ) in
/-- **Reversal** of difference modules: a difference module `(M, Φ)` over `(R, σ)` goes to the
difference module `(M, Φ⁻¹)` over `(R, σ⁻¹)`, and a horizontal map to the same module map. -/
@[expose] def reverse :
    FrobeniusModuleCat (σ : R →+* R) ⥤ FrobeniusModuleCat (σ.symm : R →+* R) where
  obj M := ofFrobenius M.carrier M.frobeniusEquiv.symm.toLinearMap
  -- The maps are built with Mathlib's `InducedCategory.homMk`, so that the underlying module map
  -- of `(reverse σ).map f` is `f.hom.f` by definition. Composites with the reversal for `σ⁻¹` land
  -- over `σ⁻¹⁻¹`, which is `σ` only after unfolding `RingEquiv.symm`, and there the rewriting
  -- lemmas for `homMkOfFrobenius` do not apply.
  map {M N} f := InducedCategory.homMk ⟨f.hom.f,
    (map_comp_linearization_hom_iff (σ := (σ.symm : R →+* R))
      (M := ofFrobenius M.carrier M.frobeniusEquiv.symm.toLinearMap)
      (N := ofFrobenius N.carrier N.frobeniusEquiv.symm.toLinearMap) f.hom.f).mpr fun m ↦ by
        rw [frobenius_ofFrobenius, frobenius_ofFrobenius]
        exact map_frobeniusEquiv_symm f m⟩
  map_id _ := hom_ext (rfl)
  map_comp _ _ := hom_ext (rfl)

/-- The reversal has the same underlying module. It holds by `rfl`, so it can be used explicitly
with `dsimp only` or `rw` to rewrite the objects appearing in the types of module maps. It is not a
`simp` lemma, since it would rewrite the types in the left-hand sides of the other lemmas about
reversal. -/
theorem reverse_obj_carrier (M : FrobeniusModuleCat (σ : R →+* R)) :
    ((reverse σ).obj M).carrier = M.carrier := rfl

/-- The reversal of a horizontal map has the same underlying module map. -/
@[simp]
theorem reverse_map_hom_f {M N : FrobeniusModuleCat (σ : R →+* R)} (f : M ⟶ N) :
    ((reverse σ).map f).hom.f = f.hom.f := (rfl)

/-- The operator of the reversal sends `m` to `Φ⁻¹ m`. -/
@[simp]
theorem reverse_frobenius_apply (M : FrobeniusModuleCat (σ : R →+* R)) (m : M.carrier) :
    ((reverse σ).obj M).frobenius m = M.frobeniusEquiv.symm m :=
  LinearMap.congr_fun (frobenius_ofFrobenius M.carrier M.frobeniusEquiv.symm.toLinearMap) m

/-- The operator of the reversal is the inverse operator. -/
@[simp]
theorem reverse_frobeniusEquiv (M : FrobeniusModuleCat (σ : R →+* R)) :
    ((reverse σ).obj M).frobeniusEquiv = M.frobeniusEquiv.symm :=
  frobeniusEquiv_ofFrobenius (σ := σ.symm) _ _

/-- Reversal does not change the underlying modules and module maps. -/
def reverseCompForgetIso : reverse σ ⋙ forget (σ.symm : R →+* R) ≅ forget (σ : R →+* R) :=
  NatIso.ofComponents (fun M ↦ Iso.refl M.carrier) fun f ↦
    (Category.comp_id _).trans ((reverse_map_hom_f f).trans (Category.id_comp _).symm)

/-- The components of `reverseCompForgetIso` are identities. -/
@[simp]
theorem reverseCompForgetIso_hom_app (M : FrobeniusModuleCat (σ : R →+* R)) :
    (reverseCompForgetIso (σ := σ)).hom.app M = 𝟙 M.carrier := (rfl)

/-- The inverse components of `reverseCompForgetIso` are identities. -/
@[simp]
theorem reverseCompForgetIso_inv_app (M : FrobeniusModuleCat (σ : R →+* R)) :
    (reverseCompForgetIso (σ := σ)).inv.app M = 𝟙 M.carrier := (rfl)

/-- Reversal is additive: it does not change the underlying module maps. -/
instance : (reverse σ).Additive where
  map_add := hom_ext (rfl)

end Reverse

section Equivalence

/-- Reversing twice returns the original difference module, since `(Φ⁻¹)⁻¹ = Φ`. The
underlying module isomorphism is the identity. -/
def reverseReverseIso (M : FrobeniusModuleCat (σ : R →+* R)) :
    (reverse σ.symm).obj ((reverse σ).obj M) ≅ M :=
  -- Built with Mathlib's `InducedCategory.isoMk`, so that the underlying module maps are the
  -- identity by definition (see the comment in `reverse`).
  InducedCategory.isoMk <| Endofunctor.Algebra.isoMk (Iso.refl M.carrier) <|
    (map_comp_linearization_hom_iff _).mpr fun m ↦
      (reverse_frobenius_apply ((reverse σ).obj M) m).trans <|
        (congrArg (fun e ↦ e.symm m) (reverse_frobeniusEquiv M)).trans (frobeniusEquiv_apply M m)

/-- The round-trip isomorphism is the identity on the underlying module. -/
@[simp]
theorem reverseReverseIso_hom_hom_f (M : FrobeniusModuleCat (σ : R →+* R)) :
    (reverseReverseIso M).hom.hom.f = 𝟙 M.carrier := (rfl)

/-- The inverse round-trip isomorphism is the identity on the underlying module. -/
@[simp]
theorem reverseReverseIso_inv_hom_f (M : FrobeniusModuleCat (σ : R →+* R)) :
    (reverseReverseIso M).inv.hom.f = 𝟙 M.carrier := (rfl)

variable (σ) in
/-- Reversal is an equivalence of categories, whose inverse is the reversal for `σ⁻¹`. -/
@[expose] def reverseEquivalence :
    FrobeniusModuleCat (σ : R →+* R) ≌ FrobeniusModuleCat (σ.symm : R →+* R) where
  functor := reverse σ
  inverse := reverse σ.symm
  -- The unit and counit components have identity underlying maps (`reverseReverseIso_hom_hom_f`)
  -- and reversal keeps module maps (`reverse_map_hom_f`), both by definition. So each naturality
  -- square is `f ≫ 𝟙 = 𝟙 ≫ f` on underlying maps. `simp` cannot close these goals: the identities
  -- live on the carriers of reversed modules, which agree with the original carriers only after
  -- unfolding, so `Category.comp_id` and `Category.id_comp` are applied by hand. The definition
  -- is exposed so that its unit and counit can be stated downstream; the proofs are tactic blocks,
  -- which are elaborated privately and so may unfold the unexposed `reverseReverseIso`.
  unitIso := NatIso.ofComponents (fun M ↦ (reverseReverseIso M).symm) fun _ ↦
    by exact hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun M ↦ reverseReverseIso (σ := σ.symm) M) fun _ ↦
    by exact hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := by exact hom_ext (Category.comp_id _)

/-- The functor of `reverseEquivalence σ` is the reversal for `σ`. -/
@[simp] theorem reverseEquivalence_functor : (reverseEquivalence σ).functor = reverse σ := (rfl)

/-- The inverse of `reverseEquivalence σ` is the reversal for `σ⁻¹`. -/
@[simp] theorem reverseEquivalence_inverse :
    (reverseEquivalence σ).inverse = reverse σ.symm := (rfl)

/-- The unit of `reverseEquivalence σ` is the inverse round-trip isomorphism. -/
@[simp]
theorem reverseEquivalence_unitIso_hom_app (M : FrobeniusModuleCat (σ : R →+* R)) :
    (reverseEquivalence σ).unitIso.hom.app M = (reverseReverseIso M).inv := (rfl)

/-- The inverse unit of `reverseEquivalence σ` is the round-trip isomorphism. -/
@[simp]
theorem reverseEquivalence_unitIso_inv_app (M : FrobeniusModuleCat (σ : R →+* R)) :
    (reverseEquivalence σ).unitIso.inv.app M = (reverseReverseIso M).hom := (rfl)

/-- The counit of `reverseEquivalence σ` is the round-trip isomorphism for `σ⁻¹`. -/
@[simp]
theorem reverseEquivalence_counitIso_hom_app (M : FrobeniusModuleCat (σ.symm : R →+* R)) :
    (reverseEquivalence σ).counitIso.hom.app M = (reverseReverseIso (σ := σ.symm) M).hom := (rfl)

/-- The inverse counit of `reverseEquivalence σ` is the inverse round-trip isomorphism for
`σ⁻¹`. -/
@[simp]
theorem reverseEquivalence_counitIso_inv_app (M : FrobeniusModuleCat (σ.symm : R →+* R)) :
    (reverseEquivalence σ).counitIso.inv.app M = (reverseReverseIso (σ := σ.symm) M).inv := (rfl)

instance : (reverse σ).IsEquivalence := (reverseEquivalence σ).isEquivalence_functor

end Equivalence

section Monoidal

/-- The operator of `M⁻ ⊗ N⁻` inverts that of `M ⊗ N`, where `⁻` denotes reversal. -/
private theorem frobenius_tensor_reverse_frobenius (M N : FrobeniusModuleCat (σ : R →+* R))
    (x : M.carrier ⊗[R] N.carrier) :
    (M ⊗ N).frobenius (((reverse σ).obj M ⊗ (reverse σ).obj N).frobenius x) = x := by
  have h (P : FrobeniusModuleCat (σ : R →+* R)) :
      P.frobenius ∘ₛₗ ((reverse σ).obj P).frobenius = LinearMap.id :=
    LinearMap.ext fun m ↦ (congrArg P.frobenius (reverse_frobenius_apply P m)).trans
      (P.frobenius_frobeniusEquiv_symm m)
  -- Both operators are tensor products of operators (`tensor_frobenius`), whose composite is the
  -- tensor product of the composites (`TensorProduct.map_map`). `map_map` is applied by `refine`,
  -- not `rw`, since the carriers of the reversed modules are those of `M` and `N` only after
  -- unfolding.
  rw [tensor_frobenius, tensor_frobenius ((reverse σ).obj M)]
  refine (map_map M.frobenius N.frobenius ((reverse σ).obj M).frobenius
    ((reverse σ).obj N).frobenius x).trans ?_
  rw [h, h]
  exact LinearMap.congr_fun (map_id (M := M.carrier) (N := N.carrier)) x

/-- The unit comparison of reversal: the unit `R` has operator `σ⁻¹`, which is the inverse of the
operator `σ` of the unit over `(R, σ)`. -/
def reverseεIso :
    𝟙_ (FrobeniusModuleCat (σ.symm : R →+* R)) ≅ (reverse σ).obj (𝟙_ _) :=
  isoMkOfFrobenius (Iso.refl (𝟙_ (ModuleCat R))) fun r ↦ by
    refine (tensorUnit_frobenius_apply (σ := (σ.symm : R →+* R)) r).trans ?_
    refine Eq.trans ?_ (reverse_frobenius_apply (𝟙_ (FrobeniusModuleCat (σ : R →+* R))) r).symm
    refine (LinearEquiv.eq_symm_apply _).mpr ?_
    exact (frobeniusEquiv_apply _ _).trans
      ((tensorUnit_frobenius_apply _).trans (σ.apply_symm_apply r))

/-- The tensor comparison of reversal: the identity of `M ⊗ N`. -/
def reverseμIso (M N : FrobeniusModuleCat (σ : R →+* R)) :
    (reverse σ).obj M ⊗ (reverse σ).obj N ≅ (reverse σ).obj (M ⊗ N) :=
  isoMkOfFrobenius (Iso.refl (M.carrier ⊗ N.carrier)) fun x ↦
    ((LinearEquiv.eq_symm_apply _).mpr ((frobeniusEquiv_apply _ _).trans
      (frobenius_tensor_reverse_frobenius M N x))).trans
      (reverse_frobenius_apply (M ⊗ N) x).symm

/-- The unit comparison of reversal is the identity of `R`. -/
@[simp]
theorem reverseεIso_hom_hom_f :
    (reverseεIso (σ := σ)).hom.hom.f = 𝟙 (𝟙_ (ModuleCat R)) :=
  isoMkOfFrobenius_hom_hom_f (M := 𝟙_ _) (N := (reverse σ).obj (𝟙_ _)) _ _

/-- The inverse unit comparison of reversal is the identity of `R`. -/
@[simp]
theorem reverseεIso_inv_hom_f :
    (reverseεIso (σ := σ)).inv.hom.f = 𝟙 (𝟙_ (ModuleCat R)) :=
  isoMkOfFrobenius_inv_hom_f (M := 𝟙_ _) (N := (reverse σ).obj (𝟙_ _)) _ _

/-- The tensor comparison of reversal is the identity of `M ⊗ N`. -/
@[simp]
theorem reverseμIso_hom_hom_f (M N : FrobeniusModuleCat (σ : R →+* R)) :
    (reverseμIso M N).hom.hom.f = 𝟙 (M.carrier ⊗ N.carrier) :=
  isoMkOfFrobenius_hom_hom_f (M := (reverse σ).obj M ⊗ (reverse σ).obj N)
    (N := (reverse σ).obj (M ⊗ N)) _ _

/-- The inverse tensor comparison of reversal is the identity of `M ⊗ N`. -/
@[simp]
theorem reverseμIso_inv_hom_f (M N : FrobeniusModuleCat (σ : R →+* R)) :
    (reverseμIso M N).inv.hom.f = 𝟙 (M.carrier ⊗ N.carrier) :=
  isoMkOfFrobenius_inv_hom_f (M := (reverse σ).obj M ⊗ (reverse σ).obj N)
    (N := (reverse σ).obj (M ⊗ N)) _ _

/-- Reversal is a monoidal functor, with identity unit and tensor comparisons. -/
def reverseCoreMonoidal : (reverse σ).CoreMonoidal where
  -- On underlying modules, reversal acts as the identity functor `𝟭 (ModuleCat R)`, and its
  -- comparison maps are identities, as are `ε (𝟭 _)` and `μ (𝟭 _)`. After `ext1` and `simp only`,
  -- each goal is therefore, after unfolding `(𝟭 _).map f = f` and those identity comparison maps,
  -- the corresponding coherence law of `𝟭 (ModuleCat R)`, which closes it. `simp` cannot close
  -- these goals directly, since `(X ⊗ Y).carrier` and `X.carrier ⊗ Y.carrier` agree only after
  -- unfolding the tensor product of difference modules.
  εIso := reverseεIso
  μIso := reverseμIso
  μIso_hom_natural_left f X := by
    ext1
    simp only [reverse_obj_carrier, comp_hom_f, whiskerRight_hom_f, reverse_map_hom_f,
      reverseμIso_hom_hom_f]
    exact Functor.LaxMonoidal.μ_natural_left (𝟭 (ModuleCat R)) f.hom.f X.carrier
  μIso_hom_natural_right X f := by
    ext1
    simp only [reverse_obj_carrier, comp_hom_f, whiskerLeft_hom_f, reverse_map_hom_f,
      reverseμIso_hom_hom_f]
    exact Functor.LaxMonoidal.μ_natural_right (𝟭 (ModuleCat R)) X.carrier f.hom.f
  associativity X Y Z := by
    ext1
    simp only [reverse_obj_carrier, comp_hom_f, whiskerRight_hom_f, reverseμIso_hom_hom_f,
      reverse_map_hom_f, associator_hom_hom_f, whiskerLeft_hom_f]
    exact Functor.LaxMonoidal.associativity (𝟭 (ModuleCat R)) X.carrier Y.carrier Z.carrier
  left_unitality X := by
    ext1
    simp only [reverse_obj_carrier, leftUnitor_hom_hom_f, comp_hom_f, whiskerRight_hom_f,
      reverseεIso_hom_hom_f, reverseμIso_hom_hom_f, reverse_map_hom_f]
    exact Functor.LaxMonoidal.left_unitality (𝟭 (ModuleCat R)) X.carrier
  right_unitality X := by
    ext1
    simp only [reverse_obj_carrier, rightUnitor_hom_hom_f, comp_hom_f, whiskerLeft_hom_f,
      reverseεIso_hom_hom_f, reverseμIso_hom_hom_f, reverse_map_hom_f]
    exact Functor.LaxMonoidal.right_unitality (𝟭 (ModuleCat R)) X.carrier

/-- Reversal is a strong monoidal functor. -/
instance : (reverse σ).Monoidal := reverseCoreMonoidal.toMonoidal

/-- The unit morphism of the monoidal functor `reverse σ` is the identity of `R`. -/
@[simp]
theorem reverse_ε_hom_f :
    (Functor.LaxMonoidal.ε (reverse σ)).hom.f = 𝟙 (𝟙_ (ModuleCat R)) :=
  reverseεIso_hom_hom_f

/-- The tensorator of the monoidal functor `reverse σ` is the identity of `M ⊗ N`. -/
@[simp]
theorem reverse_μ_hom_f (M N : FrobeniusModuleCat (σ : R →+* R)) :
    (Functor.LaxMonoidal.μ (reverse σ) M N).hom.f = 𝟙 (M.carrier ⊗ N.carrier) :=
  reverseμIso_hom_hom_f M N

/-- The counit morphism of the monoidal functor `reverse σ` is the identity of `R`. -/
@[simp]
theorem reverse_η_hom_f :
    (Functor.OplaxMonoidal.η (reverse σ)).hom.f = 𝟙 (𝟙_ (ModuleCat R)) :=
  reverseεIso_inv_hom_f

/-- The inverse tensorator of the monoidal functor `reverse σ` is the identity of `M ⊗ N`. -/
@[simp]
theorem reverse_δ_hom_f (M N : FrobeniusModuleCat (σ : R →+* R)) :
    (Functor.OplaxMonoidal.δ (reverse σ) M N).hom.f = 𝟙 (M.carrier ⊗ N.carrier) :=
  reverseμIso_inv_hom_f M N

/-- Reversal is braided (symmetric) monoidal: its tensorator is the identity, and both braidings
are the swap of the underlying tensor product. -/
instance : (reverse σ).Braided where
  braided M N := hom_ext <| by
    simp only [comp_hom_f, reverse_μ_hom_f, reverse_map_hom_f, braiding_hom_hom_f]
    -- The identities live on the carriers of tensor products of reversed modules, which agree
    -- with `M.carrier ⊗ N.carrier` only after unfolding, so `simp` cannot apply
    -- `Category.id_comp` and `Category.comp_id`.
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The inverse of `reverseEquivalence σ`, which is the reversal for `σ⁻¹`, is braided monoidal. -/
instance : (reverseEquivalence σ).inverse.Braided :=
  inferInstanceAs (reverse σ.symm).Braided

/-- The functor of `reverseEquivalence σ`, which is the reversal for `σ`, is braided monoidal. -/
instance : (reverseEquivalence σ).functor.Braided :=
  inferInstanceAs (reverse σ).Braided

/-- Reversal is a monoidal equivalence: its unit and counit are compatible with the tensor
comparisons of the reversals for `σ` and `σ⁻¹`. -/
instance : (reverseEquivalence σ).IsMonoidal where
  -- All maps in both conditions are identities on underlying modules. The functors, the unit and
  -- the counit of `reverseEquivalence σ` are the reversals and the round-trip isomorphisms by
  -- definition, and carriers of reversed modules agree with the original ones only after
  -- unfolding. So the formulas are chained with `Eq.trans`, since `simp` cannot apply them.
  leftAdjoint_ε := hom_ext <| (reverse_ε_hom_f (σ := σ.symm)).trans <| .symm <|
    (congrArg₂ (· ≫ ·) (reverseReverseIso_inv_hom_f (𝟙_ (FrobeniusModuleCat (σ : R →+* R))))
      (reverse_η_hom_f (σ := σ))).trans (Category.comp_id _)
  leftAdjoint_μ M N := by
    have hc : ((reverseEquivalence σ).counitIso.hom.app M ⊗ₘ
        (reverseEquivalence σ).counitIso.hom.app N).hom.f = 𝟙 (M.carrier ⊗ N.carrier) := by
      rw [tensorHom_hom_f]
      exact (congrArg₂ (· ⊗ₘ ·) (reverseReverseIso_hom_hom_f (σ := σ.symm) M)
        (reverseReverseIso_hom_hom_f (σ := σ.symm) N)).trans (id_tensorHom_id _ _)
    refine hom_ext <| (reverse_μ_hom_f (σ := σ.symm) M N).trans <| .symm <|
      (congrArg₂ (· ≫ ·) (reverseReverseIso_inv_hom_f
        ((reverse σ.symm).obj M ⊗ (reverse σ.symm).obj N : FrobeniusModuleCat (σ : R →+* R)))
        (congrArg₂ (· ≫ ·) (reverse_δ_hom_f (σ := σ) _ _) hc)).trans ?_
    exact (Category.id_comp _).trans (Category.id_comp _)

end Monoidal

section FiniteProjective

/-- The reversal of a difference module is finite projective exactly when the module is, since
reversal does not change the underlying module. -/
theorem isFiniteProjective_reverse_obj_iff (M : FrobeniusModuleCat (σ : R →+* R)) :
    isFiniteProjective (σ.symm : R →+* R) ((reverse σ).obj M) ↔
      isFiniteProjective (σ : R →+* R) M := by
  rw [isFiniteProjective_iff, isFiniteProjective_iff, reverse_obj_carrier]

variable (σ) in
/-- Reversal restricted to finite projective difference modules. It is braided monoidal. -/
abbrev reverseFiniteProjective :
    (isFiniteProjective (σ : R →+* R)).FullSubcategory ⥤
      (isFiniteProjective (σ.symm : R →+* R)).FullSubcategory :=
  (isFiniteProjective (σ.symm : R →+* R)).lift ((isFiniteProjective (σ : R →+* R)).ι ⋙ reverse σ)
    fun M ↦ (isFiniteProjective_reverse_obj_iff M.obj).mpr M.property

variable (σ) in
/-- The reversal for `σ⁻¹`, restricted to finite projective difference modules, as a functor to the
modules over `(R, σ)`. It is braided monoidal. -/
abbrev reverseFiniteProjectiveInverse :
    (isFiniteProjective (σ.symm : R →+* R)).FullSubcategory ⥤
      (isFiniteProjective (σ : R →+* R)).FullSubcategory :=
  (isFiniteProjective (σ : R →+* R)).lift
    ((isFiniteProjective (σ.symm : R →+* R)).ι ⋙ (reverseEquivalence σ).inverse)
    fun M ↦ (isFiniteProjective_reverse_obj_iff (σ := σ.symm) M.obj).mpr M.property

/-- The operator of the restricted reversal for `σ⁻¹` of `M` is the inverse of the operator of
`M`. For `reverseFiniteProjective σ`, `simp` gets this from `reverse_frobenius_apply`. -/
@[simp]
theorem reverseFiniteProjectiveInverse_obj_frobenius_apply
    (M : (isFiniteProjective (σ.symm : R →+* R)).FullSubcategory) (m : M.obj.carrier) :
    ((reverseFiniteProjectiveInverse σ).obj M).obj.frobenius m = M.obj.frobeniusEquiv.symm m :=
  -- The operator on the left is semilinear over `σ`, which is `σ⁻¹⁻¹` by definition.
  reverse_frobenius_apply (σ := σ.symm) M.obj m

/-- Reversal of finite projective difference modules is braided monoidal. -/
instance : (reverseFiniteProjective σ).Braided :=
  ObjectProperty.braidedLift (isFiniteProjective (σ.symm : R →+* R))
    ((isFiniteProjective (σ : R →+* R)).ι ⋙ reverse σ) _

/-- The reversal for `σ⁻¹` of finite projective difference modules is braided monoidal. -/
instance : (reverseFiniteProjectiveInverse σ).Braided :=
  ObjectProperty.braidedLift (isFiniteProjective (σ : R →+* R))
    ((isFiniteProjective (σ.symm : R →+* R)).ι ⋙ (reverseEquivalence σ).inverse) _

variable (σ) in
/-- Reversal is an equivalence between the finite projective difference modules over `(R, σ)` and
over `(R, σ⁻¹)`. -/
@[expose] def reverseFiniteProjectiveEquivalence :
    (isFiniteProjective (σ : R →+* R)).FullSubcategory ≌
      (isFiniteProjective (σ.symm : R →+* R)).FullSubcategory :=
  -- As for `reverseEquivalence`, the definition is exposed only so that the formulas for the unit
  -- and the counit below can be stated: their types contain the functor and the inverse.
  (reverseEquivalence σ).congrFullSubcategory (P := isFiniteProjective (σ : R →+* R))
    (Q := isFiniteProjective (σ.symm : R →+* R)) <| by
      ext M
      exact isFiniteProjective_reverse_obj_iff M

/-- The functor of `reverseFiniteProjectiveEquivalence σ` is restricted reversal. -/
@[simp]
theorem reverseFiniteProjectiveEquivalence_functor :
    (reverseFiniteProjectiveEquivalence σ).functor = reverseFiniteProjective σ := (rfl)

/-- The inverse of `reverseFiniteProjectiveEquivalence σ` is restricted reversal for `σ⁻¹`. -/
@[simp]
theorem reverseFiniteProjectiveEquivalence_inverse :
    (reverseFiniteProjectiveEquivalence σ).inverse = reverseFiniteProjectiveInverse σ := (rfl)

/-- The unit of `reverseFiniteProjectiveEquivalence σ` is the inverse round-trip isomorphism. -/
@[simp]
theorem reverseFiniteProjectiveEquivalence_unitIso_hom_app_hom
    (M : (isFiniteProjective (σ : R →+* R)).FullSubcategory) :
    ((reverseFiniteProjectiveEquivalence σ).unitIso.hom.app M).hom =
      (reverseReverseIso M.obj).inv :=
  ((reverseEquivalence σ).congrFullSubcategory_unitIso_hom_app_hom _ M).trans
    (reverseEquivalence_unitIso_hom_app M.obj)

/-- The inverse unit of `reverseFiniteProjectiveEquivalence σ` is the round-trip isomorphism. -/
@[simp]
theorem reverseFiniteProjectiveEquivalence_unitIso_inv_app_hom
    (M : (isFiniteProjective (σ : R →+* R)).FullSubcategory) :
    ((reverseFiniteProjectiveEquivalence σ).unitIso.inv.app M).hom =
      (reverseReverseIso M.obj).hom :=
  ((reverseEquivalence σ).congrFullSubcategory_unitIso_inv_app_hom _ M).trans
    (reverseEquivalence_unitIso_inv_app M.obj)

/-- The counit of `reverseFiniteProjectiveEquivalence σ` is the round-trip isomorphism for
`σ⁻¹`. -/
@[simp]
theorem reverseFiniteProjectiveEquivalence_counitIso_hom_app_hom
    (M : (isFiniteProjective (σ.symm : R →+* R)).FullSubcategory) :
    ((reverseFiniteProjectiveEquivalence σ).counitIso.hom.app M).hom =
      (reverseReverseIso (σ := σ.symm) M.obj).hom :=
  ((reverseEquivalence σ).congrFullSubcategory_counitIso_hom_app_hom _ M).trans
    (reverseEquivalence_counitIso_hom_app M.obj)

/-- The inverse counit of `reverseFiniteProjectiveEquivalence σ` is the inverse round-trip
isomorphism for `σ⁻¹`. -/
@[simp]
theorem reverseFiniteProjectiveEquivalence_counitIso_inv_app_hom
    (M : (isFiniteProjective (σ.symm : R →+* R)).FullSubcategory) :
    ((reverseFiniteProjectiveEquivalence σ).counitIso.inv.app M).hom =
      (reverseReverseIso (σ := σ.symm) M.obj).inv :=
  ((reverseEquivalence σ).congrFullSubcategory_counitIso_inv_app_hom _ M).trans
    (reverseEquivalence_counitIso_inv_app M.obj)

/-- The functor of `reverseFiniteProjectiveEquivalence σ` is braided monoidal. -/
instance : (reverseFiniteProjectiveEquivalence σ).functor.Braided :=
  -- The functor is this one by `reverseFiniteProjectiveEquivalence_functor`.
  inferInstanceAs (reverseFiniteProjective σ).Braided

/-- The inverse of `reverseFiniteProjectiveEquivalence σ` is braided monoidal. -/
instance : (reverseFiniteProjectiveEquivalence σ).inverse.Braided :=
  -- The inverse is this functor by `reverseFiniteProjectiveEquivalence_inverse`.
  inferInstanceAs (reverseFiniteProjectiveInverse σ).Braided

/-- Reversal of finite projective difference modules is a monoidal equivalence. -/
instance : (reverseFiniteProjectiveEquivalence σ).IsMonoidal :=
  (reverseEquivalence σ).isMonoidal_congrFullSubcategory _

instance : (reverseFiniteProjective σ).IsEquivalence :=
  reverseFiniteProjectiveEquivalence_functor (σ := σ) ▸ inferInstance

instance : (reverseFiniteProjectiveInverse σ).IsEquivalence :=
  reverseFiniteProjectiveEquivalence_inverse (σ := σ) ▸ inferInstance

/-- Restricted reversal does not change the underlying modules and module maps. -/
def reverseFiniteProjectiveCompForgetIso :
    reverseFiniteProjective σ ⋙ (isFiniteProjective _).ι ⋙ forget (σ.symm : R →+* R) ≅
      (isFiniteProjective _).ι ⋙ forget (σ : R →+* R) :=
  Functor.isoWhiskerLeft (isFiniteProjective (σ : R →+* R)).ι reverseCompForgetIso

/-- The components of `reverseFiniteProjectiveCompForgetIso` are identities. -/
@[simp]
theorem reverseFiniteProjectiveCompForgetIso_hom_app
    (M : (isFiniteProjective (σ : R →+* R)).FullSubcategory) :
    (reverseFiniteProjectiveCompForgetIso (σ := σ)).hom.app M = 𝟙 M.obj.carrier := (rfl)

/-- The inverse components of `reverseFiniteProjectiveCompForgetIso` are identities. -/
@[simp]
theorem reverseFiniteProjectiveCompForgetIso_inv_app
    (M : (isFiniteProjective (σ : R →+* R)).FullSubcategory) :
    (reverseFiniteProjectiveCompForgetIso (σ := σ)).inv.app M = 𝟙 M.obj.carrier := (rfl)

/-- Restricted reversal for `σ⁻¹` does not change the underlying modules and module maps. -/
def reverseFiniteProjectiveInverseCompForgetIso :
    reverseFiniteProjectiveInverse σ ⋙ (isFiniteProjective _).ι ⋙ forget (σ : R →+* R) ≅
      (isFiniteProjective _).ι ⋙ forget (σ.symm : R →+* R) :=
  Functor.isoWhiskerLeft (isFiniteProjective (σ.symm : R →+* R)).ι
    (reverseCompForgetIso (σ := σ.symm))

/-- The components of `reverseFiniteProjectiveInverseCompForgetIso` are identities. -/
@[simp]
theorem reverseFiniteProjectiveInverseCompForgetIso_hom_app
    (M : (isFiniteProjective (σ.symm : R →+* R)).FullSubcategory) :
    (reverseFiniteProjectiveInverseCompForgetIso (σ := σ)).hom.app M = 𝟙 M.obj.carrier := (rfl)

/-- The inverse components of `reverseFiniteProjectiveInverseCompForgetIso` are identities. -/
@[simp]
theorem reverseFiniteProjectiveInverseCompForgetIso_inv_app
    (M : (isFiniteProjective (σ.symm : R →+* R)).FullSubcategory) :
    (reverseFiniteProjectiveInverseCompForgetIso (σ := σ)).inv.app M = 𝟙 M.obj.carrier := (rfl)

end FiniteProjective

section ExtendScalars

open ChangeOfRings

variable {S : Type u} [CommRing S] {τ : S ≃+* S} (f : R →+* S)
  (h : f.comp (σ : R →+* R) = (τ : S →+* S).comp f)

/-- The component of `extendScalarsCompReverseIso` at `M`, in the inverse direction. -/
private def extendScalarsReverseIso (M : FrobeniusModuleCat (σ : R →+* R)) :
    (extendScalars f (RingHom.comp_symm_eq_symm_comp h)).obj ((reverse σ).obj M) ≅
      (reverse τ).obj ((extendScalars f h).obj M) :=
  isoMkOfFrobenius (Iso.refl _) <|
    map_extendScalars_frobenius f (RingHom.comp_symm_eq_symm_comp h) (M := (reverse σ).obj M)
      (N := (reverse τ).obj ((extendScalars f h).obj M)) _ fun m ↦ by
        -- Both sides are `1 ⊗ Φ⁻¹ m`: the base change of `M` sends `1 ⊗ Φ⁻¹ m` to `1 ⊗ m`.
        refine Eq.trans ?_ (reverse_frobenius_apply ((extendScalars f h).obj M) _).symm
        refine (LinearEquiv.eq_symm_apply _).mpr ?_
        refine (frobeniusEquiv_apply _ _).trans ?_
        refine (extendScalars_frobenius_tmul f h M 1 (((reverse σ).obj M).frobenius m)).trans ?_
        rw [map_one]
        exact congrArg (fun x : M.carrier ↦ (1 : S) ⊗ₜ[R,f] x)
          ((congrArg M.frobenius (reverse_frobenius_apply M m)).trans
            (M.frobenius_frobeniusEquiv_symm m))

/-- The components of `extendScalarsReverseIso` are identities. -/
private theorem extendScalarsReverseIso_hom_hom_f (M : FrobeniusModuleCat (σ : R →+* R)) :
    (extendScalarsReverseIso f h M).hom.hom.f = 𝟙 ((ModuleCat.extendScalars f).obj M.carrier) :=
  isoMkOfFrobenius_hom_hom_f
    (M := (extendScalars f (RingHom.comp_symm_eq_symm_comp h)).obj ((reverse σ).obj M))
    (N := (reverse τ).obj ((extendScalars f h).obj M)) _ _

private theorem extendScalarsReverseIso_inv_hom_f (M : FrobeniusModuleCat (σ : R →+* R)) :
    (extendScalarsReverseIso f h M).inv.hom.f = 𝟙 ((ModuleCat.extendScalars f).obj M.carrier) :=
  isoMkOfFrobenius_inv_hom_f
    (M := (extendScalars f (RingHom.comp_symm_eq_symm_comp h)).obj ((reverse σ).obj M))
    (N := (reverse τ).obj ((extendScalars f h).obj M)) _ _

/-- Reversal commutes with base change: the base change of `(M, Φ⁻¹)` is the reversal of the base
change of `(M, Φ)`, both with operator `s ⊗ m ↦ τ⁻¹ s ⊗ Φ⁻¹ m`. The comparison is the identity of
`S ⊗_R M`. The base change of the reversal is along `f`, which intertwines `σ⁻¹` and `τ⁻¹`. -/
def extendScalarsCompReverseIso :
    extendScalars f h ⋙ reverse τ ≅
      reverse σ ⋙ extendScalars f (RingHom.comp_symm_eq_symm_comp h) :=
  NatIso.ofComponents (fun M ↦ (extendScalarsReverseIso f h M).symm) fun φ ↦ by
    ext1
    simp only [Functor.comp_map, Iso.symm_hom, comp_hom_f, reverse_map_hom_f,
      extendScalars_map_hom_f, extendScalarsReverseIso_inv_hom_f]
    -- The identities are stated on the carriers of the base-changed reversals, which agree with
    -- `S ⊗_R M` only after unfolding, so `simp` cannot apply `Category.comp_id` and `id_comp`.
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The components of `extendScalarsCompReverseIso` are identities. -/
@[simp]
theorem extendScalarsCompReverseIso_hom_app_hom_f (M : FrobeniusModuleCat (σ : R →+* R)) :
    ((extendScalarsCompReverseIso f h).hom.app M).hom.f =
      𝟙 ((ModuleCat.extendScalars f).obj M.carrier) :=
  extendScalarsReverseIso_inv_hom_f f h M

/-- The inverse components of `extendScalarsCompReverseIso` are identities. -/
@[simp]
theorem extendScalarsCompReverseIso_inv_app_hom_f (M : FrobeniusModuleCat (σ : R →+* R)) :
    ((extendScalarsCompReverseIso f h).inv.app M).hom.f =
      𝟙 ((ModuleCat.extendScalars f).obj M.carrier) :=
  extendScalarsReverseIso_hom_hom_f f h M

end ExtendScalars

section Matrix

open Module Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In a finite basis, the system matrix of the reversal is `σ⁻¹(A)⁻¹`, where `A` is the system
matrix of the original module. -/
@[simp]
theorem systemMatrix_reverse (M : FrobeniusModuleCat (σ : R →+* R)) (b : Basis ι R M.carrier) :
    ((reverse σ).obj M).systemMatrix b =
      (GeneralLinearGroup.map (σ.symm : R →+* R) (M.systemMatrix b))⁻¹ := by
  rw [← _root_.inv_inj, inv_inv]
  ext i j
  rw [GeneralLinearGroup.map_apply]
  -- Write `y` for the coordinates of `Φ⁻¹ (b j)`. The `j`-th column of the inverse system matrix
  -- of the reversal is `y`, since `σ⁻¹` fixes the coordinates `Pi.single j 1` of `b j`.
  set y := b.repr (M.frobeniusEquiv.symm (b j))
  have hb : (σ.symm : R →+* R) ∘ b.repr (b j) = Pi.single j 1 := by
    ext k
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have h1 : (((((reverse σ).obj M).systemMatrix b)⁻¹ : GL ι R) : Matrix ι ι R) i j = y i :=
    calc _ = ((((((reverse σ).obj M).systemMatrix b)⁻¹ : GL ι R) : Matrix ι ι R) *ᵥ
            ((σ.symm : R →+* R) ∘ b.repr (b j))) i := by rw [hb, mulVec_single_one, col_apply]
      _ = b.repr (((reverse σ).obj M).frobenius (b j)) i :=
        (congrFun (repr_frobenius ((reverse σ).obj M) b (b j)) i).symm
      _ = y i := congrArg (fun v ↦ b.repr v i) (reverse_frobenius_apply M (b j))
  -- The `j`-th column of `A` is `σ y`, by the coordinate formula for `Φ` at `Φ⁻¹ (b j)`.
  have h2 := congrArg ((M.systemMatrix b : Matrix ι ι R) *ᵥ ·)
    (repr_frobenius M b (M.frobeniusEquiv.symm (b j)))
  simp only [frobenius_frobeniusEquiv_symm, mulVec_mulVec, Units.mul_inv, one_mulVec,
    Basis.repr_self, Finsupp.coe_single, mulVec_single_one] at h2
  have h3 : (M.systemMatrix b : Matrix ι ι R) i j = σ (y i) := congrFun h2 i
  rw [h1, h3]
  exact (σ.symm_apply_apply (y i)).symm

end Matrix

end TauCeti.FrobeniusModuleCat
