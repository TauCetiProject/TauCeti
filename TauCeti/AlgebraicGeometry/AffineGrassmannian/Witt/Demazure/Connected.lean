/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect.AffineLine
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.BaseChange
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.FilteredColimit
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.Algebra.Category.CommAlgCat.Perfect.WittVector
import TauCeti.Algebra.Module.ValuationRing
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.ValuativeCriterion
import TauCeti.LinearAlgebra.End.SquareZero
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.AlgHom

/-!
# Regular functions and connectedness of the Demazure functor of a Witt vector module

Let `k` be a perfect field of characteristic `p`, let `Q` be a `W(k)`-module and let `Dem_μ(Q)` be
the functor of Demazure filtrations of type `μ` of `Q` on perfect `k`-algebras
(`TauCeti.AffineGrassmannian.wittDemazureFunctor`). For `Q = W(k)ⁿ ⧸ Λ` its points over `S` are the
Demazure filtrations of type `μ` of the quotient of `W(S)ⁿ` by the lattice spanned by `Λ`. So for
`Λ` in the bounded piece `Gr_{≤μ}(k)` of the Witt vector affine Grassmannian it describes the fibre
over `Λ` of the Demazure resolution `D_μ → Gr_{≤μ}`
(`TauCeti.AffineGrassmannian.isFiber_perfectAlgebraWittDemazureResolutionToSchubert`). If
`Dem_μ(Q)` has a point over `k`, then every regular function on it is constant, that is,
`H⁰(Dem_μ(Q), 𝒪) = k`. It follows that `Dem_μ(Q)` is connected. Since `k` is any perfect field, and
the base change of `Dem_μ(Q)` to a perfect field `L ⊇ k` is `Dem_μ(W(L) ⊗ Q)`
(`TauCeti.AffineGrassmannian.wittDemazureBaseChangeIso`), it is geometrically connected.

## Main results

* `TauCeti.AffineGrassmannian.existsUnique_wittDemazureFunctor_app_eq_algebraMap`: regular functions
  on `Dem_μ(Q)` are constant.
* `TauCeti.AffineGrassmannian.existsUnique_wittDemazureFunctor_app_eq_const`: `Dem_μ(Q)` is
  connected, in the sense that locally constant functions on it are constant.

## The proof

Bhatt and Scholze prove that `RΓ(Dem_μ(Q), 𝒪) = k`. Here only `H⁰` is computed, by an elementary
argument which joins the points of `Dem_μ(Q)` by chains of projective lines.

Let `φ` be an endomorphism of `Q` with `φ ∘ φ = 0`. For a filtration `F` over `k`, the filtrations
`(1 + [t] φ) F` form a family over the perfect affine line, with value `F` at `t = 0`. By the
valuative criterion it extends to `t = ∞`, and a regular function takes the same values at `t = 0`
and at `t = ∞`. The first step of the value at `∞` contains the image under `φ` of the first step of
`F` and the elements of that step killed by `φ`. Linear algebra over the valuation ring `W(k)`
(`TauCeti.exists_reflTransGen_submodule_eq`) shows that finitely many such moves
link any two filtrations to filtrations with the same first step. These lie in a common fibre of the
map to the Grassmannian, which is a Demazure functor of type `μ - 1`, and induction applies. So a
regular function has a single value at the points over `k`, and by base change at the points over
each perfect field. These detect its values on every perfect, hence reduced, algebra.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 7.13 and 7.14.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017), Lemma 1.18.
-/

public section

open CategoryTheory Finset Module TensorProduct CommAlgCat TauCeti.CommAlgCat
open TauCeti.CommAlgCat.PerfectFpAlgCat (affineLine)

universe u

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

local notation "𝕎" => WittVector p

namespace TauCeti.AffineGrassmannian

variable {ι : Type*} [Fintype ι] {μ : ι → ℕ} {Q : Type u} [AddCommGroup Q]
  [Module (WittVector p R) Q]

/-! ### Shears -/

section Shear

/-- The step `N 1` of a filtration of `W(S) ⊗ Q`. -/
private abbrev stepOne {S : PerfectFpAlgCat.{u} p R} (G : (wittDemazureFunctor p μ Q).obj S) :
    Submodule ((wittVector p R).obj S.obj) ((wittVector p R).obj S.obj ⊗[𝕎 R] Q) :=
  Ideal.Filtration.N (Ideal.DemazureFiltration.toFiltration G) 1

variable (Q) in
/-- The base change map `W(S) ⊗ Q → W(T) ⊗ Q` along `f : S ⟶ T`. -/
private noncomputable abbrev extend {S T : PerfectFpAlgCat.{u} p R} (f : S ⟶ T) :
    ((wittVector p R).obj S.obj ⊗[𝕎 R] Q) →ₗ[𝕎 R] ((wittVector p R).obj T.obj ⊗[𝕎 R] Q) :=
  ((wittVector p R).map f.hom).hom.toLinearMap.rTensor Q

private theorem extend_comp {S T U : PerfectFpAlgCat.{u} p R} (f : S ⟶ T) (g : T ⟶ U) (x) :
    extend Q (f ≫ g) x = extend Q g (extend Q f x) := by
  have : ((wittVector p R).map (f ≫ g).hom).hom =
      ((wittVector p R).map g.hom).hom.comp ((wittVector p R).map f.hom).hom := by
    rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, CommAlgCat.hom_comp]
  rw [extend, this, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp, LinearMap.comp_apply]

private theorem extend_id {S : PerfectFpAlgCat.{u} p R} (x) : extend Q (𝟙 S) x = x := by
  have : ((wittVector p R).map (𝟙 S : S ⟶ S).hom).hom = .id _ _ := by
    rw [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, CommAlgCat.hom_id]
  rw [extend, this, AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply]

private theorem extend_mem_stepOne {S T : PerfectFpAlgCat.{u} p R} (f : S ⟶ T)
    {G : (wittDemazureFunctor p μ Q).obj S} {x} (hx : x ∈ stepOne G) :
    extend Q f x ∈ stepOne ((wittDemazureFunctor p μ Q).map f G) := by
  rw [wittDemazureFunctor_map_apply]
  exact Ideal.DemazureFiltration.rTensor_mem_map_N hx

/-- The Teichmüller representative of `s` in `W(S)`. -/
private noncomputable def teich {S : PerfectFpAlgCat.{u} p R} (s : S.obj) :
    (wittVector p R).obj S.obj :=
  WittVector.teichmuller p s

private theorem teich_zero (S : PerfectFpAlgCat.{u} p R) : teich (0 : S.obj) = 0 :=
  WittVector.teichmuller_zero p

private theorem map_teich {S T : PerfectFpAlgCat.{u} p R} (f : S ⟶ T) (s : S.obj) :
    ((wittVector p R).map f.hom).hom (teich s) = teich (f.hom.hom s) :=
  (wittVector_map_hom_apply p f.hom _).trans
    (WittVector.map_teichmuller _ (f.hom.hom : S.obj →+* T.obj) s)

private theorem teich_mul_teich_eq_one {S : PerfectFpAlgCat.{u} p R} {s t : S.obj}
    (h : s * t = 1) : teich s * teich t = 1 :=
  ((WittVector.teichmuller p).map_mul s t).symm.trans
    ((congrArg _ h).trans (WittVector.teichmuller p).map_one)

variable {φ : Q →ₗ[WittVector p R] Q} (hφ : φ ∘ₗ φ = 0)

/-- For `φ ∘ φ = 0`, the automorphism `1 + [s] φ` of `W(S) ⊗ Q`, with inverse `1 - [s] φ`. -/
private noncomputable def shearEquiv {S : PerfectFpAlgCat.{u} p R} (s : S.obj) :
    ((wittVector p R).obj S.obj ⊗[𝕎 R] Q) ≃ₗ[(wittVector p R).obj S.obj]
      ((wittVector p R).obj S.obj ⊗[𝕎 R] Q) :=
  (teich s • φ.baseChange ((wittVector p R).obj S.obj)).idAddEquiv <| by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, ← LinearMap.baseChange_comp, hφ,
      LinearMap.baseChange_zero, smul_zero]

private theorem shearEquiv_apply {S : PerfectFpAlgCat.{u} p R} (s : S.obj) (x) :
    shearEquiv hφ s x = x + teich s • φ.baseChange _ x := by
  rw [shearEquiv, LinearMap.idAddEquiv_apply, LinearMap.smul_apply]

/-- The image of a filtration of `W(S) ⊗ Q` under `1 + [s] φ`. -/
private noncomputable def shear {S : PerfectFpAlgCat.{u} p R} (s : S.obj) :
    (wittDemazureFunctor p μ Q).obj S ≃ (wittDemazureFunctor p μ Q).obj S :=
  Ideal.DemazureFiltration.congr rfl (shearEquiv hφ s)

private theorem map_shear {S T : PerfectFpAlgCat.{u} p R} (f : S ⟶ T) (s : S.obj)
    (G : (wittDemazureFunctor p μ Q).obj S) :
    (wittDemazureFunctor p μ Q).map f (shear hφ s G) =
      shear hφ (f.hom.hom s) ((wittDemazureFunctor p μ Q).map f G) := by
  rw [wittDemazureFunctor_map_apply, wittDemazureFunctor_map_apply]
  refine Ideal.DemazureFiltration.map_congr _ _ _ _ _ (fun x ↦ ?_)
  rw [shearEquiv_apply, shearEquiv_apply, map_add, AlgHom.rTensor_toLinearMap_apply_smul,
    map_teich, LinearMap.rTensor_baseChange]

private theorem shear_zero {S : PerfectFpAlgCat.{u} p R} (G : (wittDemazureFunctor p μ Q).obj S) :
    shear hφ (0 : S.obj) G = G :=
  Ideal.DemazureFiltration.congr_eq_self
    (fun x ↦ by rw [shearEquiv_apply, teich_zero, zero_smul, add_zero]) G

private theorem add_smul_mem_stepOne_shear {S : PerfectFpAlgCat.{u} p R} {s : S.obj}
    {G : (wittDemazureFunctor p μ Q).obj S} {x} (hx : x ∈ stepOne G) :
    x + teich s • φ.baseChange _ x ∈ stepOne (shear hφ s G) := by
  have := (Ideal.DemazureFiltration.apply_mem_congr_N_iff (h := rfl)
    (e := shearEquiv hφ s)).2 hx
  rwa [shearEquiv_apply] at this

/-- Let `z` over `V` extend the generic fibre over `E` of the family `(1 + [t] φ) G` over `A`, and
let `v` be a map out of `V` that sends `s = t⁻¹` to `0`. If `w` over `V` and an element `x` of `N 1`
of `G` agree over `E`, then the image of `φ w` under `v` lies in `N 1` of the image of `z`, and so
does that of `w` when `φ w = 0`. -/
private theorem extend_mem_stepOne_of_map_eq_shear {A V T : PerfectFpAlgCat.{u} p R}
    {E : PerfectFpAlgCat.{u} p V.obj} (hE : Function.Injective (perfectStructureMap E).hom.hom)
    {α : A ⟶ (perfectRestrictScalars (algebraMap R V.obj)).obj E} {t : A.obj} {s : V.obj}
    (hts : α.hom.hom t * (perfectStructureMap E).hom.hom s = 1) {v : V ⟶ T} (hs : v.hom.hom s = 0)
    {G : (wittDemazureFunctor p μ Q).obj A} {z : (wittDemazureFunctor p μ Q).obj V}
    (hz : (wittDemazureFunctor p μ Q).map (perfectStructureMap E) z =
      (wittDemazureFunctor p μ Q).map α (shear hφ t G))
    {x} (hx : x ∈ stepOne G) {w} (hw : extend Q (perfectStructureMap E) w = extend Q α x) :
    extend Q v (φ.baseChange _ w) ∈ stepOne ((wittDemazureFunctor p μ Q).map v z) ∧
      (φ.baseChange _ w = 0 → extend Q v w ∈ stepOne ((wittDemazureFunctor p μ Q).map v z)) := by
  -- An element of `W(V) ⊗ Q` lies in `N 1` of `z` if its image over `E` is in `N 1` of the family.
  have key (u : (wittVector p R).obj V.obj ⊗[𝕎 R] Q) (hu : extend Q (perfectStructureMap E) u ∈
      stepOne ((wittDemazureFunctor p μ Q).map α (shear hφ t G))) :
      extend Q v u ∈ stepOne ((wittDemazureFunctor p μ Q).map v z) :=
    extend_mem_stepOne v ((rTensor_mem_wittDemazureFunctor_map_N_one_iff (Q := Q) hE).1 (hz ▸ hu))
  -- Over `E`, the element `w + t φ w` lies in `N 1` of the family.
  have hwG := extend_mem_stepOne α (add_smul_mem_stepOne_shear hφ (s := t) hx)
  rw [map_add, AlgHom.rTensor_toLinearMap_apply_smul, map_teich, LinearMap.rTensor_baseChange,
    ← hw] at hwG
  refine ⟨?_, fun h ↦ key w ?_⟩
  · -- Multiply by `s = t⁻¹`, and set `s = 0` in `s w + φ w`.
    have hsw := key (teich s • w + φ.baseChange _ w) <| by
      have := Submodule.smul_mem _ (teich ((perfectStructureMap E).hom.hom s)) hwG
      rw [smul_add, smul_smul, teich_mul_teich_eq_one ((mul_comm _ _).trans hts), one_smul] at this
      rwa [map_add, AlgHom.rTensor_toLinearMap_apply_smul, map_teich, LinearMap.rTensor_baseChange]
    rwa [map_add, AlgHom.rTensor_toLinearMap_apply_smul, map_teich, hs, teich_zero, zero_smul,
      zero_add] at hsw
  · rwa [← LinearMap.rTensor_baseChange, h, map_zero, smul_zero, add_zero] at hwG

end Shear

/-! ### Specialization at infinity -/

section Field

variable {k : Type u} [Field k] [CharP k p] [PerfectRing k p] {Q : Type u} [AddCommGroup Q]
  [Module (WittVector p k) Q]

/-- `k` as a perfect algebra over itself. -/
local notation "k₀" => PerfectFpAlgCat.ofPerfectRing (p := p) (S := k) (CharP.cast_eq_zero k p)

/-- A `W(k)`-module with a Demazure filtration over `k` is finite. -/
private theorem finite_of_point (F : (wittDemazureFunctor p μ Q).obj k₀) :
    Module.Finite (𝕎 k) Q := by
  let W := (wittVector p k).obj (k₀).obj
  have hW : Function.Bijective (algebraMap (𝕎 k) W) := bijective_algebraMap_wittVector_obj_of p
  have : Module.Finite W (W ⊗[𝕎 k] Q) := by
    refine Module.finite_def.2 ?_
    rw [← Ideal.DemazureFiltration.N_zero F]
    exact Module.Finite.iff_fg.1 (Ideal.DemazureFiltration.finite_N F 0)
  have : Module.Finite (𝕎 k) W := .of_surjective (Algebra.linearMap (𝕎 k) W) hW.2
  have : Module.Finite (𝕎 k) (W ⊗[𝕎 k] Q) := .trans W _
  exact .equiv ((TensorProduct.congr (LinearEquiv.ofBijective (Algebra.linearMap (𝕎 k) W) hW).symm
    (.refl _ Q)).trans (TensorProduct.lid (𝕎 k) Q))

/-- **The limit of `(1 + t φ) F` as `t → ∞`.** Let `φ` be an endomorphism of `Q` with `φ ∘ φ = 0`.
For `F` in `Dem_μ(Q)(k)` there is `F'` in `Dem_μ(Q)(k)` on which every regular function takes the
same value as on `F`, such that `φ` maps `N 1` of `F` into `N 1` of `F'`, and the elements of `N 1`
of `F` killed by `φ` lie in `N 1` of `F'`. -/
private theorem exists_limit {φ : Q →ₗ[WittVector p k] Q} (hφ : φ ∘ₗ φ = 0)
    (F : (wittDemazureFunctor p μ Q).obj k₀) :
    ∃ F' : (wittDemazureFunctor p μ Q).obj k₀,
      (∀ f : wittDemazureFunctor p μ Q ⟶ affineLine p k, f.app _ F = f.app _ F') ∧
      ∀ w ∈ stepOne F, φ.baseChange _ w ∈ stepOne F' ∧
        (φ.baseChange _ w = 0 → w ∈ stepOne F') := by
  have := finite_of_point F
  obtain ⟨A, V, E, α, a₀, v₀, iA, iV, _, -, -, _, _, hts, ht, hs, hc⟩ :=
    PerfectFpAlgCat.exists_affineLine_germ_infinity p k
  set t : A.obj := iA Polynomial.X
  set s : V.obj := iV PowerSeries.X
  let hk := PerfectFpAlgCat.isInitialOfPerfectRing (S := k) (CharP.cast_eq_zero k p)
  have hE : Function.Injective (perfectStructureMap E).hom.hom := fun x y h ↦ by
    rw [perfectStructureMap_hom_hom_apply, perfectStructureMap_hom_hom_apply] at h
    exact IsFractionRing.injective V.obj E.obj h
  let D : PerfectFpAlgCat.{u} p k ⥤ Type u := wittDemazureFunctor p μ Q
  -- The family `G = (1 + t φ) F` over the affine line, with value `F` at `t = 0`, and the
  -- extension `z` of its generic fibre to a neighbourhood of `∞`. Then `F'` is the value of `z`.
  let G := shear hφ t (D.map (hk.to A) F)
  have hG : D.map a₀ G = F := by
    rw [map_shear, ht, shear_zero, ← Functor.map_comp_apply, hk.to_comp, hk.to_self,
      Functor.map_id_apply]
  obtain ⟨z, hz⟩ := surjective_wittDemazureFunctor_map_perfectStructureMap μ E
    (rTensor_wittVector_map_injective hE Q) (D.map α G)
  refine ⟨D.map v₀ z, fun f ↦ ?_, fun w hw ↦ ?_⟩
  · -- The values of `f` on `G` and on `z` agree over `E`. By definition `affineLine p k` acts on a
    -- map of algebras by its underlying function.
    have h : a₀.hom.hom (f.app A G) = v₀.hom.hom (f.app V z) := hc _ _ <|
      (NatTrans.naturality_apply f α G).symm.trans <|
        (congrArg _ hz).symm.trans (NatTrans.naturality_apply f (perfectStructureMap E) z)
    exact (congrArg _ hG).symm.trans <| (NatTrans.naturality_apply f a₀ G).trans <|
      h.trans (NatTrans.naturality_apply f v₀ z).symm
  let w' := extend Q (hk.to V) w
  have hw' : extend Q v₀ w' = w := by
    rw [← extend_comp, hk.to_comp, hk.to_self, extend_id]
  have hwα : extend Q (perfectStructureMap E) w' = extend Q α (extend Q (hk.to A) w) := by
    rw [← extend_comp, ← extend_comp, hk.to_comp, hk.to_comp]
  have h := extend_mem_stepOne_of_map_eq_shear hφ hE hts hs hz (extend_mem_stepOne (hk.to A) hw) hwα
  rw [LinearMap.rTensor_baseChange, hw'] at h
  exact ⟨h.1, fun h0 ↦ h.2 (by rw [← LinearMap.rTensor_baseChange, h0, map_zero])⟩

/-! ### Linking -/

/-- The elements `n` of `Q` for which `1 ⊗ n` lies in the step `N 1` of `F`. -/
private noncomputable def stepOneComap (F : (wittDemazureFunctor p μ Q).obj k₀) :
    Submodule (𝕎 k) Q :=
  ((stepOne F).restrictScalars (𝕎 k)).comap (TensorProduct.mk (𝕎 k) _ Q 1)

private theorem mem_stepOneComap {F : (wittDemazureFunctor p μ Q).obj k₀} {n : Q} :
    n ∈ stepOneComap F ↔ 1 ⊗ₜ n ∈ stepOne F :=
  Iff.rfl

/-- Every element of `W(k) ⊗[W(k)] Q` is of the form `1 ⊗ₜ n`. -/
private theorem exists_one_tmul_eq (z : (wittVector p k).obj (k₀).obj ⊗[𝕎 k] Q) :
    ∃ n : Q, 1 ⊗ₜ n = z :=
  TensorProduct.mk_surjective (𝕎 k) Q ((wittVector p k).obj (k₀).obj)
    (bijective_algebraMap_wittVector_obj_of p).2 z

private theorem stepOne_le_of_stepOneComap_le
    {F G : (wittDemazureFunctor p μ Q).obj k₀} (h : stepOneComap F ≤ stepOneComap G) :
    stepOne F ≤ stepOne G := fun z hz ↦ by
  obtain ⟨n, rfl⟩ := exists_one_tmul_eq z
  exact mem_stepOneComap.1 (h (mem_stepOneComap.2 hz))

/-- Any two points of `Dem_μ(Q)(k)` can be replaced by points with the same step `N 1`, without
changing the values of the regular functions. -/
private theorem exists_stepOne_eq (F G : (wittDemazureFunctor p μ Q).obj k₀) :
    ∃ F' G' : (wittDemazureFunctor p μ Q).obj k₀,
      (∀ f : wittDemazureFunctor p μ Q ⟶ affineLine p k, f.app _ F = f.app _ F') ∧
      (∀ f : wittDemazureFunctor p μ Q ⟶ affineLine p k, f.app _ G = f.app _ G') ∧
      stepOne F' = stepOne G' := by
  have := finite_of_point F
  have : Module.FinitePresentation (𝕎 k) Q := Module.finitePresentation_of_finite _ _
  have hs (F : (wittDemazureFunctor p μ Q).obj k₀) :
      IsLocalRing.maximalIdeal (𝕎 k) • ⊤ ≤ stepOneComap F := by
    rw [(WittVector.irreducible p).maximalIdeal_eq]
    refine Submodule.smul_le.2 fun r hr n _ ↦ ?_
    rw [mem_stepOneComap, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one,
      ← mul_one (algebraMap _ _ r), ← smul_eq_mul, ← smul_tmul']
    exact Ideal.DemazureFiltration.smul_top_le_N_one F
      (Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) trivial)
  have hs' (F G : (wittDemazureFunctor p μ Q).obj k₀)
      (h : stepOneComap F ≤ stepOneComap G) : stepOneComap F = stepOneComap G := by
    have := Ideal.DemazureFiltration.N_succ_eq_of_le G F (i := 0)
      ((Ideal.DemazureFiltration.N_zero G).trans (Ideal.DemazureFiltration.N_zero F).symm)
      (stepOne_le_of_stepOneComap_le h)
    exact Submodule.ext fun n ↦ iff_of_eq (congrArg (1 ⊗ₜ n ∈ ·) this.symm)
  let r (F G : (wittDemazureFunctor p μ Q).obj k₀) : Prop :=
    ∀ f : wittDemazureFunctor p μ Q ⟶ affineLine p k, f.app _ F = f.app _ G
  have hr {F G} (h : Relation.ReflTransGen r F G) : r F G :=
    h.rec (fun _ ↦ rfl) fun _ h' h f ↦ (h f).trans (h' f)
  obtain ⟨F', G', hF, hG, h⟩ := exists_reflTransGen_submodule_eq (r := r)
    stepOneComap hs hs' (fun φ hφ F ↦ by
      obtain ⟨F', hF', h⟩ := exists_limit hφ F
      refine ⟨F', hF', fun n hn ↦ ?_⟩
      have := h _ hn
      rw [TensorProduct.mk_apply, LinearMap.baseChange_tmul] at this
      exact ⟨this.1, fun h0 ↦ this.2 (by rw [h0, tmul_zero])⟩) F G
  exact ⟨F', G', hr hF, hr hG, (stepOne_le_of_stepOneComap_le h.le).antisymm
    (stepOne_le_of_stepOneComap_le h.ge)⟩

end Field

/-! ### Regular functions -/

omit [Fact p.Prime] in
/-- Let `j : Y ⟶ X|_S` be a map from a functor `Y` on perfect `S`-algebras to the restriction of a
functor `X` on perfect `R`-algebras. If regular functions on `Y` do not separate the `S`-points of
`Y`, then regular functions on `X` do not separate those `S`-points of `X` that come from `Y`. -/
private theorem app_eq_app_of_mem_range {S : PerfectFpAlgCat.{u} p R}
    {X : PerfectFpAlgCat.{u} p R ⥤ Type u} {Y : PerfectFpAlgCat.{u} p S.obj ⥤ Type u}
    (j : Y ⟶ perfectRestrictScalars (algebraMap R S.obj) ⋙ X)
    (hY : ∀ (f : Y ⟶ affineLine p S.obj) (y z : Y.obj (.self S)), f.app _ y = f.app _ z)
    (f : X ⟶ affineLine p R) {x y : X.obj S}
    (hx : X.map (perfectStructureMap (.self S)) x ∈ Set.range (j.app (.self S)))
    (hy : X.map (perfectStructureMap (.self S)) y ∈ Set.range (j.app (.self S))) :
    f.app S x = f.app S y := by
  obtain ⟨x', hx'⟩ := hx
  obtain ⟨y', hy'⟩ := hy
  -- The restriction of `f` to `Y`; restriction of scalars does not change underlying sets.
  let f' : Y ⟶ affineLine p S.obj :=
    { app T := j.app T ≫ f.app ((perfectRestrictScalars (algebraMap R S.obj)).obj T)
      naturality T T' χ := by
        rw [← Category.assoc, j.naturality, Category.assoc, Category.assoc]
        exact congrArg _ (f.naturality _) }
  have h : f.app _ (j.app _ x') = f.app _ (j.app _ y') := hY f' x' y'
  rw [hx', hy'] at h
  -- The structure map `S → S` of `S` over itself is an isomorphism.
  refine ((affineLine p R).mapIso (asIso (perfectStructureMap (.self S)))).toEquiv.injective ?_
  exact (NatTrans.naturality_apply f _ x).symm.trans (h.trans (NatTrans.naturality_apply f _ y))

section Field

variable {k : Type u} [Field k] [CharP k p] [PerfectRing k p] {Q : Type u} [AddCommGroup Q]
  [Module (WittVector p k) Q]

/-- `k` as a perfect algebra over itself. -/
local notation "k₀" => PerfectFpAlgCat.ofPerfectRing (p := p) (S := k) (CharP.cast_eq_zero k p)

/-- A regular function on `Dem_μ(Q)` takes the same value at all points over the base field. -/
private theorem app_base_eq (f : wittDemazureFunctor p μ Q ⟶ affineLine p k)
    (F G : (wittDemazureFunctor p μ Q).obj k₀) : f.app _ F = f.app _ G := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ j, μ j ≤ n := ⟨univ.sup μ, fun j ↦ le_sup (mem_univ j)⟩
  induction n generalizing μ Q with
  | zero =>
    have hμ (j) : μ j = 0 := Nat.le_zero.1 (hn j)
    have := Ideal.DemazureFiltration.subsingleton_of_forall_eq_zero F hμ
    exact congrArg _ (Ideal.DemazureFiltration.ext fun i ↦ Subsingleton.elim _ _)
  | succ n ih =>
    obtain ⟨F', G', hF, hG, h⟩ := exists_stepOne_eq F G
    rw [hF, hG]
    -- Now `F'` and `G'` have the same first step `g`, so they come from the fibre over `g`.
    let g := (wittDemazureToGrassmannian p μ Q).app _ F'
    have hg : (wittDemazureToGrassmannian p μ Q).app _ G' = g :=
      wittDemazureToGrassmannian_app_eq_iff.2 h.symm
    obtain ⟨K, -, -, j, hj, -⟩ := exists_isFiber_wittDemazureToGrassmannian k₀ g
    refine app_eq_app_of_mem_range j (fun f y z ↦ ih f y z fun i ↦ Nat.sub_le_iff_le_add.2 (hn i))
      f (hj.mem_range_iff.2 ?_) (hj.mem_range_iff.2 ?_)
    · exact NatTrans.naturality_apply (wittDemazureToGrassmannian p μ Q) _ F'
    · exact (NatTrans.naturality_apply (wittDemazureToGrassmannian p μ Q) _ G').trans
        (congrArg _ hg)

/-- **Regular functions on the Demazure functor are constant.** Let `k` be a perfect field of
characteristic `p` and `Q` a `W(k)`-module that has a Demazure filtration of type `μ`. Every regular
function on `Dem_μ(Q)`, that is, every natural map `f` from `Dem_μ(Q)` to the affine line on perfect
`k`-algebras, is the constant function with value a unique `c : k`. -/
theorem existsUnique_wittDemazureFunctor_app_eq_algebraMap
    (hQ : Nonempty ((wittDemazureFunctor p μ Q).obj k₀))
    (f : wittDemazureFunctor p μ Q ⟶ affineLine p k) :
    ∃! c : k, ∀ (S : PerfectFpAlgCat.{u} p k) (x : (wittDemazureFunctor p μ Q).obj S),
      f.app S x = algebraMap k S.obj c := by
  obtain ⟨F⟩ := hQ
  let hk := PerfectFpAlgCat.isInitialOfPerfectRing (S := k) (CharP.cast_eq_zero k p)
  refine ⟨f.app _ F, fun S x ↦ ?_, fun c hc ↦ (hc _ F).symm⟩
  -- It suffices to compare the two functions at the points of `S` with values in perfect fields.
  have hS (a b : S.obj) (h : ∀ ⦃L : Type u⦄ [Field L] [CharP L p] [PerfectRing L p]
      (φ : S.obj →+* L), φ a = φ b) : a = b :=
    sub_eq_zero.1 <| eq_zero_of_forall_map_perfectField_eq_zero p S.property.natCast_eq_zero
      fun L _ _ _ φ ↦ by rw [map_sub, h, sub_self]
  refine hS _ _ fun L _ _ _ φ ↦ ?_
  let _ : Algebra k L := (φ.comp (algebraMap k S.obj)).toAlgebra
  let T : PerfectFpAlgCat.{u} p k :=
    ⟨.of k L, isPerfectFpAlgebra_iff.2 ⟨inferInstance, CharP.cast_eq_zero L p⟩⟩
  let φ' : S ⟶ T := ObjectProperty.homMk (CommAlgCat.ofHom { φ with commutes' _ := rfl })
  -- Over `L` both values are values of `f` at points of `Dem_μ(W(L) ⊗ Q)`.
  have h : f.app T ((wittDemazureFunctor p μ Q).map φ' x) =
      f.app T ((wittDemazureFunctor p μ Q).map (hk.to T) F) := by
    let e := wittDemazureBaseChangeIso p μ Q T
    have he (y) : y ∈ Set.range (e.hom.app (PerfectFpAlgCat.self T)) :=
      ((e.app (PerfectFpAlgCat.self T)).toEquiv.surjective y)
    exact app_eq_app_of_mem_range e.hom (fun f y z ↦ app_base_eq (k := L) f y z) f (he _) (he _)
  -- The map from `k` to `T` sends `c` to `algebraMap k L c`, which by definition is
  -- `φ (algebraMap k S c)`.
  exact (NatTrans.naturality_apply f φ' x).symm.trans <|
    (h.trans (NatTrans.naturality_apply f (hk.to T) F)).trans ((hk.to T).hom.hom.commutes _)

/-- **The Demazure functor is connected.** Let `k` be a perfect field of characteristic `p` and `Q`
a `W(k)`-module that has a Demazure filtration of type `μ`. Every natural map `g` which sends the
points of `Dem_μ(Q)` over a perfect `k`-algebra `S` to locally constant functions on `Spec S` with
values in a set `T` is constant, with a unique value `t : T`. For a set `T` with two elements this
says that `Dem_μ(Q)` is not the disjoint union of two nonempty open subfunctors. -/
theorem existsUnique_wittDemazureFunctor_app_eq_const {T : Type u}
    (hQ : Nonempty ((wittDemazureFunctor p μ Q).obj k₀))
    (g : wittDemazureFunctor p μ Q ⟶ ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat k) CommRingCat ⋙
      PrimeSpectrum.locallyConstantFunctor T) :
    ∃! t : T, ∀ (S : PerfectFpAlgCat.{u} p k) (x : (wittDemazureFunctor p μ Q).obj S),
      g.app S x = LocallyConstant.const _ t := by
  classical
  obtain ⟨F⟩ := hQ
  -- The spectrum of `k` is a point.
  let gF : LocallyConstant (PrimeSpectrum k) T := g.app _ F
  let t := gF ⊥
  have ht : gF = LocallyConstant.const (PrimeSpectrum k) t :=
    LocallyConstant.ext fun q ↦ congrArg _ (Subsingleton.elim q ⊥)
  -- Let `e S x : S` be the function on `Spec S` which is `1` where `g` takes the value `t`, and `0`
  -- elsewhere. This is a regular function, so it is constant, with the value `1` which it has at
  -- `F`.
  let χ (a : T) : k := if a = t then 1 else 0
  let e : wittDemazureFunctor p μ Q ⟶ affineLine p k := g ≫
    { app S := ↾fun a : LocallyConstant (PrimeSpectrum S.obj) T ↦
        PrimeSpectrum.locallyConstantAlgHom k S.obj (a.map χ)
      naturality S S' ψ := by
        ext a
        exact (PrimeSpectrum.algHom_locallyConstantAlgHom ψ.hom.hom
          (LocallyConstant.map χ a)).symm }
  obtain ⟨c, hc, -⟩ := existsUnique_wittDemazureFunctor_app_eq_algebraMap ⟨F⟩ e
  -- By definition `e` sends `x` over `S` to the element of `S` defined by `(g.app S x).map χ`.
  have hc1 : c = 1 := by
    have h : PrimeSpectrum.locallyConstantAlgHom k k (gF.map χ) = c :=
      hc _ F
    rw [ht] at h
    exact h.symm.trans ((PrimeSpectrum.locallyConstantAlgHom_const (χ t)).trans (ite_eq_left rfl))
  refine ⟨t, fun S x ↦ LocallyConstant.ext fun q ↦ ?_, fun t' ht' ↦
    (LocallyConstant.congr_fun (ht' _ F) (⊥ : PrimeSpectrum k)).symm⟩
  let gx : LocallyConstant (PrimeSpectrum S.obj) T := g.app S x
  have h : gx.map χ = LocallyConstant.const _ 1 :=
    PrimeSpectrum.locallyConstantAlgHom_injective k S.obj <| (hc S x).trans <| by
      rw [hc1, PrimeSpectrum.locallyConstantAlgHom_const]
  by_contra hq
  exact zero_ne_one ((ite_eq_right hq).symm.trans (LocallyConstant.congr_fun h q))

end Field

end TauCeti.AffineGrassmannian
