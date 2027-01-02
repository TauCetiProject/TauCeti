/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Exact
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.Basis.FixedBySemilinear
import TauCeti.LinearAlgebra.Basis.RangeSpan

/-!
# Fixed vectors of linearized Frobenius modules over a ring of constants

Let `(S, σ)` be a commutative ring with an endomorphism and `c : A →+* S` a ring homomorphism whose
image is fixed by `σ`, for instance `ℤ_[p] → W(k)` for the Witt vector Frobenius. The
Frobenius-fixed vectors `M^{F = 1}` of a linearized Frobenius module `M` over `(S, σ)` form an
`A`-module, which is functorial in `M` (`TauCeti.FrobeniusModuleCat.fixedVectors`). It is the
module `ker (F - 1)` over the fixed ring `S^{σ = 1}`, with scalars restricted to `A`, and it comes
with the inclusion `M^{F = 1} → M`, semilinear along `c`
(`TauCeti.FrobeniusModuleCat.fixedVectorsι`), and with the comparison
`S ⊗_A M^{F = 1} → M`, `s ⊗ x ↦ s • x` (`TauCeti.FrobeniusModuleCat.fixedVectorsComparison`).

Suppose that `c` is injective with image the whole fixed ring `S^{σ = 1}`, and that `M` has a
basis of fixed vectors. The coordinates of a fixed vector in this basis are fixed by `σ`, so the
basis is also a basis of the `A`-module `M^{F = 1}`. Hence the comparison is an isomorphism, and
every `A`-linear map from `M^{F = 1}` to the fixed vectors of any `N` comes from a unique morphism
`M ⟶ N`.

## Main definitions

* `TauCeti.FrobeniusModuleCat.fixedVectors c hc`: the functor `M ↦ M^{F = 1}` to `A`-modules.
* `TauCeti.FrobeniusModuleCat.tensorUnitHomEquiv`: morphisms from the unit to `M` are the vectors
  of `M` fixed by the Frobenius.
* `TauCeti.FrobeniusModuleCat.fixedVectorsι`: the inclusion `M^{F = 1} → M`.
* `TauCeti.FrobeniusModuleCat.fixedVectorsLift`: the universal property of `M^{F = 1}`.
* `TauCeti.FrobeniusModuleCat.fixedVectorsComparison`: the map `S ⊗_A M^{F = 1} → M`.

## Main results

* `TauCeti.FrobeniusModuleCat.exact_fixedVectors_map`: the functor `M ↦ M^{F = 1}` is left exact.
* `TauCeti.FrobeniusModuleCat.exists_basis_fixedVectors`: a basis of fixed vectors of `M` is a
  basis of `M^{F = 1}` over `A`.
* `TauCeti.FrobeniusModuleCat.isIso_fixedVectorsComparison`: if `M` has a basis of fixed vectors,
  the comparison is an isomorphism.
* `TauCeti.FrobeniusModuleCat.fixedVectors_map_bijective`: if `M` has a basis of fixed vectors,
  morphisms `M ⟶ N` are the same as `A`-linear maps `M^{F = 1} → N^{F = 1}`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §4.1.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 1.5.4.
-/

public section

noncomputable section

open CategoryTheory Function Module MonoidalCategory
open scoped ChangeOfRings

universe v u

namespace TauCeti.FrobeniusModuleCat

variable {A : Type v} {S : Type u} [CommRing A] [CommRing S] {σ : S →+* S} (c : A →+* S)
  (hc : ∀ a, σ (c a) = c a)

/-- The functor sending a linearized Frobenius module `M` over `(S, σ)` to the module of its
Frobenius-fixed vectors, over a ring `A` with a map `c : A →+* S` whose image is fixed by `σ`. It
is the module `ker (F - 1)` over `S^{σ = 1}`, with scalars restricted along `c`. -/
def fixedVectors : FrobeniusModuleCat σ ⥤ ModuleCat.{u} A where
  obj M := (ModuleCat.restrictScalars (c.codRestrict (σ.eqLocus (RingHom.id S)) hc)).obj
    (ModuleCat.of _ (LinearMap.ker M.frobeniusSubOne))
  map f := (ModuleCat.restrictScalars _).map (ModuleCat.ofHom (kerMap f))
  map_id M := by
    rw [kerMap_id]
    exact (ModuleCat.restrictScalars _).map_id _
  map_comp f g := by
    rw [kerMap_comp, ModuleCat.ofHom_comp]
    exact (ModuleCat.restrictScalars _).map_comp _ _

/-- The map induced by `f` on fixed vectors has underlying function `kerMap f`. The two sides have
the same type because the carrier of `(fixedVectors c hc).obj M` is `ker (F - 1)`, by unfolding
`fixedVectors` and `ModuleCat.restrictScalars`. -/
private theorem coe_fixedVectors_map {M N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    ⇑((fixedVectors c hc).map f) = ⇑(kerMap f) :=
  rfl

variable (M : FrobeniusModuleCat σ)

/-- The morphism `s ↦ s • m` from the unit to `M` given by a fixed vector `m`. -/
private def homOfFixedPoint (m : fixedPoints M.frobenius) : 𝟙_ (FrobeniusModuleCat σ) ⟶ M :=
  homMkOfFrobenius (M := 𝟙_ (FrobeniusModuleCat σ))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton S M.carrier m.val)) fun r ↦ by
      have key (s : S) : σ s • m.val = M.frobenius (s • m.val) := by
        rw [map_smulₛₗ, m.property]
      -- The carrier of the unit is `S`, on which the Frobenius is `σ`.
      exact (congrArg (fun s : S ↦ s • m.val) (tensorUnit_frobenius_apply (σ := σ) r)).trans
        (key r)

private theorem homOfFixedPoint_hom_f_apply (m : fixedPoints M.frobenius) (s : S) :
    (homOfFixedPoint M m).hom.f s = s • (m : M.carrier) :=
  -- The carrier of the unit is `S` by definition, so that `s : S` can be evaluated.
  (congrArg (fun k : (𝟙_ (FrobeniusModuleCat σ)).carrier ⟶ M.carrier ↦ k s)
    (homMkOfFrobenius_hom_f _ _)).trans (LinearMap.toSpanSingleton_apply S M.carrier m.val s)

/-- **Morphisms out of the unit are fixed vectors**: a morphism `g : 𝟙_ ⟶ M` of linearized
Frobenius modules corresponds to the vector `g 1`, which is fixed by the Frobenius of `M`. -/
def tensorUnitHomEquiv : (𝟙_ (FrobeniusModuleCat σ) ⟶ M) ≃ fixedPoints M.frobenius where
  toFun g := ⟨g.hom.f (1 : S), (map_frobenius g (1 : S)).symm.trans <| congrArg g.hom.f <|
    (tensorUnit_frobenius_apply (1 : S)).trans (map_one σ)⟩
  invFun := homOfFixedPoint M
  left_inv _ := hom_ext <| ModuleCat.hom_ext <| LinearMap.ext_ring <|
    (homOfFixedPoint_hom_f_apply M _ 1).trans (one_smul S _)
  right_inv m := Subtype.ext <| (homOfFixedPoint_hom_f_apply M m 1).trans (one_smul S _)

/-- The fixed vector of a morphism `g` out of the unit is `g 1`. -/
@[simp]
theorem coe_tensorUnitHomEquiv (g : 𝟙_ (FrobeniusModuleCat σ) ⟶ M) :
    (tensorUnitHomEquiv M g : M.carrier) = g.hom.f (1 : S) := (rfl)

/-- The morphism out of the unit given by a fixed vector `m` is `s ↦ s • m`. -/
@[simp]
theorem tensorUnitHomEquiv_symm_apply_hom_f (m : fixedPoints M.frobenius) (s : S) :
    ((tensorUnitHomEquiv M).symm m).hom.f s = s • (m : M.carrier) :=
  homOfFixedPoint_hom_f_apply M m s

/-- The inclusion `M^{F = 1} → M` of the Frobenius-fixed vectors, semilinear along `c`. -/
def fixedVectorsι : (fixedVectors c hc).obj M →ₛₗ[c] M.carrier where
  toFun x := (x : LinearMap.ker M.frobeniusSubOne).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fixedVectorsι_injective : Injective (M.fixedVectorsι c hc) := Subtype.val_injective

/-- The elements of `M^{F = 1}` are fixed by the Frobenius of `M`. -/
@[simp]
theorem frobenius_fixedVectorsι (x : (fixedVectors c hc).obj M) :
    M.frobenius (M.fixedVectorsι c hc x) = M.fixedVectorsι c hc x :=
  M.mem_ker_frobeniusSubOne.mp (x : LinearMap.ker M.frobeniusSubOne).property

/-- The image of `M^{F = 1} → M` consists of the vectors fixed by the Frobenius. -/
theorem mem_range_fixedVectorsι_iff {m : M.carrier} :
    m ∈ Set.range (M.fixedVectorsι c hc) ↔ M.frobenius m = m := by
  refine ⟨?_, fun h ↦ ⟨(⟨m, M.mem_ker_frobeniusSubOne.mpr h⟩ : LinearMap.ker _), rfl⟩⟩
  rintro ⟨x, rfl⟩
  exact M.frobenius_fixedVectorsι c hc x

section Lift

variable {M c} {P : Type*} [AddCommGroup P] [Module A P]

/-- **Universal property of the fixed vectors.** A map `h : P → M` from an `A`-module, semilinear
along `c` and with values in the vectors fixed by the Frobenius, factors through an `A`-linear map
`P → M^{F = 1}`. -/
def fixedVectorsLift (h : P →ₛₗ[c] M.carrier) (hF : ∀ x, M.frobenius (h x) = h x) :
    P →ₗ[A] (fixedVectors c hc).obj M where
  toFun x := (⟨h x, M.mem_ker_frobeniusSubOne.mpr (hF x)⟩ : LinearMap.ker M.frobeniusSubOne)
  map_add' x y := Subtype.ext (map_add h x y)
  map_smul' a x := Subtype.ext (h.map_smulₛₗ a x)

@[simp]
theorem fixedVectorsι_fixedVectorsLift (h : P →ₛₗ[c] M.carrier)
    (hF : ∀ x, M.frobenius (h x) = h x) (x : P) :
    M.fixedVectorsι c hc (fixedVectorsLift hc h hF x) = h x :=
  (rfl)

end Lift

/-- On fixed vectors, the map induced by a morphism `f` is `f`. -/
@[simp]
theorem fixedVectorsι_map {M N : FrobeniusModuleCat σ} (f : M ⟶ N)
    (x : (fixedVectors c hc).obj M) :
    N.fixedVectorsι c hc ((fixedVectors c hc).map f x) = f.hom.f (M.fixedVectorsι c hc x) := by
  rw [coe_fixedVectors_map]
  -- `fixedVectorsι` is the inclusion of the submodule `ker (F - 1)` by definition
  exact kerMap_apply_val f x

/-- The functor of fixed vectors preserves injections. -/
theorem fixedVectors_map_injective {M N : FrobeniusModuleCat σ} {f : M ⟶ N}
    (hf : Injective f.hom.f) : Injective ((fixedVectors c hc).map f) := by
  rw [coe_fixedVectors_map]
  exact kerMap_injective f hf

/-- The functor of fixed vectors is left exact: if `0 → M → N → P` is exact, so is
`0 → M^{F = 1} → N^{F = 1} → P^{F = 1}`. -/
theorem exact_fixedVectors_map {M N P : FrobeniusModuleCat σ} {f : M ⟶ N} {g : N ⟶ P}
    (hf : Injective f.hom.f) (h : Exact f.hom.f g.hom.f) :
    Exact ((fixedVectors c hc).map f) ((fixedVectors c hc).map g) := by
  rw [coe_fixedVectors_map, coe_fixedVectors_map]
  exact exact_kerMap f g (by rwa [coe_restrictScalarsHom, coe_restrictScalarsHom]) hf

/-- The comparison `S ⊗_A M^{F = 1} → M`, `s ⊗ x ↦ s • x`. -/
def fixedVectorsComparison :
    (ModuleCat.extendScalars.{v, u, u} c).obj ((fixedVectors c hc).obj M) ⟶ M.carrier :=
  (ModuleCat.extendScalarsHomEquivSemilinearMap c _ _).symm (M.fixedVectorsι c hc)

@[simp]
theorem fixedVectorsComparison_tmul (s : S) (x : (fixedVectors c hc).obj M) :
    M.fixedVectorsComparison c hc (s ⊗ₜ[A,c] x) = s • M.fixedVectorsι c hc x :=
  ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_tmul c _ s x

@[simp]
theorem fixedVectorsComparison_oneTmul (x : (fixedVectors c hc).obj M) :
    (M.fixedVectorsComparison c hc).hom (ModuleCat.ExtendScalars.oneTmul c _ x) =
      M.fixedVectorsι c hc x :=
  ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_oneTmul c _ x

/-- The comparison `S ⊗_A M^{F = 1} → M` is natural in `M`. -/
@[reassoc]
theorem fixedVectorsComparison_naturality {M N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    (ModuleCat.extendScalars.{v, u, u} c).map ((fixedVectors c hc).map f) ≫
        N.fixedVectorsComparison c hc =
      M.fixedVectorsComparison c hc ≫ f.hom.f :=
  (ModuleCat.extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff c _ _ _ _).mpr
    fun x ↦ (fixedVectorsι_map c hc f x).symm

section Basis

variable {M c} {ι : Type*} (b : Basis ι S M.carrier)

/-- **A basis of fixed vectors is a basis of the module of fixed vectors.** If `c : A →+* S` is
injective with image the fixed ring `S^{σ = 1}`, a basis `b` of `M` consisting of fixed vectors is
also a basis of `M^{F = 1}` over `A`. -/
theorem exists_basis_fixedVectors (hinj : Injective c) (hfix : ∀ s, σ s = s → s ∈ c.range)
    (hb : ∀ i, M.frobenius (b i) = b i) :
    ∃ t : Basis ι A ((fixedVectors c hc).obj M), ∀ i, M.fixedVectorsι c hc (t i) = b i := by
  let := c.toAlgebra
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).2 hinj
  let : Module A M.carrier := Module.compHom _ c
  have : IsScalarTower A S M.carrier := .of_compHom ..
  let j : (fixedVectors c hc).obj M →ₗ[A] M.carrier :=
    (M.fixedVectorsι c hc).toLinearMapOfCompHom fun _ _ ↦ rfl
  have hjc (x : (fixedVectors c hc).obj M) : j x = M.fixedVectorsι c hc x :=
    congrFun (LinearMap.coe_toLinearMapOfCompHom _ _) x
  have hj : Injective j := fun x y h ↦ M.fixedVectorsι_injective c hc (by rwa [← hjc, ← hjc])
  -- a vector is fixed exactly when its coordinates in `b` are, that is, when they lie in `A`
  have hr : Submodule.span A (Set.range b) = LinearMap.range j := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := (M.mem_range_fixedVectorsι_iff c hc).2 (hb i)
      exact ⟨x, (hjc x).trans hx⟩
    · rintro _ ⟨x, rfl⟩
      refine (b.mem_span_range_iff_forall_repr_mem _).2 fun i ↦ hfix _ ?_
      have h := b.eventually_forall_apply_repr_eq (G := Unit) (ρ := fun _ ↦ σ)
        (σ := fun _ ↦ M.frobenius) (F := ⊤) (x := j x) (fun i ↦ .of_forall fun _ ↦ hb i)
        (.of_forall fun _ ↦ by rw [hjc, frobenius_fixedVectorsι])
      simpa using h () i
  have hli := b.linearIndependent.restrict_scalars' A
  refine ⟨(Basis.span hli).map
    ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective j hj).symm), fun i ↦ ?_⟩
  rw [← hjc, Basis.map_apply, LinearEquiv.trans_apply]
  refine (LinearEquiv.ofInjective_symm_apply (h := hj) j _).trans ?_
  rw [LinearEquiv.coe_ofEq_apply]
  exact congrArg Subtype.val (Basis.span_apply hli i)

/-- **The comparison is an isomorphism.** If `c : A →+* S` is injective with image the fixed ring
`S^{σ = 1}` and `M` has a basis of fixed vectors, then `S ⊗_A M^{F = 1} → M` is an isomorphism. -/
theorem isIso_fixedVectorsComparison (hinj : Injective c) (hfix : ∀ s, σ s = s → s ∈ c.range)
    (hb : ∀ i, M.frobenius (b i) = b i) : IsIso (M.fixedVectorsComparison c hc) := by
  obtain ⟨t, ht⟩ := exists_basis_fixedVectors hc b hinj hfix hb
  let e := (ModuleCat.ExtendScalars.basis c t).equiv b (Equiv.refl ι)
  have he : (M.fixedVectorsComparison c hc).hom = e.toLinearMap :=
    (ModuleCat.ExtendScalars.basis c t).ext fun i ↦ by
      rw [LinearEquiv.coe_toLinearMap, Basis.equiv_apply, Equiv.refl_apply, ← ht,
        ModuleCat.ExtendScalars.basis_apply, fixedVectorsComparison_oneTmul]
  have h : M.fixedVectorsComparison c hc = e.toModuleIso.hom := ModuleCat.hom_ext <| by
    rw [he, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
  rw [h]
  infer_instance

/-- **Morphisms out of a module with a basis of fixed vectors.** If `c : A →+* S` is injective with
image the fixed ring `S^{σ = 1}` and `M` has a basis of fixed vectors, then every `A`-linear map
`M^{F = 1} → N^{F = 1}` is induced by a unique morphism `M ⟶ N`. -/
theorem fixedVectors_map_bijective (hinj : Injective c) (hfix : ∀ s, σ s = s → s ∈ c.range)
    (hb : ∀ i, M.frobenius (b i) = b i) (N : FrobeniusModuleCat σ) :
    Bijective fun f : M ⟶ N ↦ (fixedVectors c hc).map f := by
  obtain ⟨t, ht⟩ := exists_basis_fixedVectors hc b hinj hfix hb
  refine ⟨fun f g h ↦ hom_ext <| ModuleCat.hom_ext <| b.ext fun i ↦ ?_, fun g ↦ ?_⟩
  · have hi := congrArg (fun f ↦ N.fixedVectorsι c hc (f (t i))) h
    simpa only [fixedVectorsι_map, ht] using hi
  · let f := b.constr S fun i ↦ N.fixedVectorsι c hc (g (t i))
    have hf (i : ι) : f (b i) = N.fixedVectorsι c hc (g (t i)) := b.constr_basis S _ i
    have hF : f ∘ₛₗ M.frobenius = N.frobenius ∘ₛₗ f := b.ext fun i ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hb, hf, frobenius_fixedVectorsι]
    refine ⟨homMkOfFrobenius (ModuleCat.ofHom f) (LinearMap.congr_fun hF),
      ModuleCat.hom_ext <| t.ext fun i ↦ N.fixedVectorsι_injective c hc ?_⟩
    refine (fixedVectorsι_map c hc _ _).trans ?_
    rw [homMkOfFrobenius_hom_f, ht]
    exact hf i

end Basis

end TauCeti.FrobeniusModuleCat
