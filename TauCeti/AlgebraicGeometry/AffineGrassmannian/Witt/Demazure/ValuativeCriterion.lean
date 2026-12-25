/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Fiber
import TauCeti.RingTheory.Grassmannian.ValuationRing
import TauCeti.RingTheory.WittVector.BaseChange

/-!
# The valuative criterion for the Demazure functor of a Witt vector module

Let `R` be a commutative ring and `Q` a finite module over the Witt vectors `W(R)`. For a perfect
`R`-algebra `V` which is a valuation ring, with field of fractions `T`, every point over `T` of the
Demazure functor `Dem_μ(Q)` extends to `V`, provided that `W(V) ⊗ Q → W(T) ⊗ Q` is injective. This
holds for instance when `R` is a field.

The proof is by induction on the parts of `μ`. The first step of a filtration over `T` is a point
of a Grassmannian, which extends to `V` by the valuative criterion for Grassmannians, and the
remaining steps are a point over `T` of the fibre, which is the Demazure functor of type `μ - 1` of
a finite `W(V)`-module.

## Main results

* `TauCeti.AffineGrassmannian.surjective_wittDemazureFunctor_map_perfectStructureMap`: points of
  `Dem_μ(Q)` extend from the field of fractions `T` to `V`.
* `TauCeti.AffineGrassmannian.rTensor_mem_wittDemazureFunctor_map_N_one_iff`: along an injective map
  `S → T`, the step `N 1` over `S` is the preimage of the step `N 1` over `T`.
* `TauCeti.AffineGrassmannian.rTensor_wittVector_map_injective`: over a field `k`, the map
  `W(S) ⊗ Q → W(T) ⊗ Q` is injective for an injective map `S → T`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13.
-/

public section

open CategoryTheory Finset Function Module TensorProduct CommAlgCat TauCeti.CommAlgCat
open scoped Module.Grassmannian

universe u

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

local notation "𝕎" => WittVector p

namespace TauCeti.AffineGrassmannian

variable {ι : Type*} [Fintype ι] {μ : ι → ℕ} {Q : Type u} [AddCommGroup Q]
  [Module (WittVector p R) Q]

/-- Along an injective map `S → T` of perfect `R`-algebras, the step `N 1` of a filtration of
`W(S) ⊗ Q` is the preimage of the step `N 1` of its base change to `T`. -/
theorem rTensor_mem_wittDemazureFunctor_map_N_one_iff {S T : PerfectFpAlgCat.{u} p R} {f : S ⟶ T}
    (hf : Injective f.hom.hom)
    {G : ((Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R)
      ((wittVector p R).obj S.obj))).DemazureFiltration μ ((wittVector p R).obj S.obj ⊗[𝕎 R] Q)}
    {z : (wittVector p R).obj S.obj ⊗[𝕎 R] Q} :
    ((wittVector p R).map f.hom).hom.toLinearMap.rTensor Q z ∈ Ideal.Filtration.N
      (Ideal.DemazureFiltration.toFiltration ((wittDemazureFunctor p μ Q).map f G)) 1 ↔
        z ∈ G.N 1 := by
  -- Read both sides in the Grassmannian, where membership is reflected by injective maps.
  refine rTensor_mem_toSubmodule_wittDemazureToGrassmannian_app_iff.symm.trans
    (Iff.trans ?_ rTensor_mem_toSubmodule_wittDemazureToGrassmannian_app_iff)
  have hnat := NatTrans.naturality_apply (wittDemazureToGrassmannian p μ Q) f G
  have hcoeff := congr($(congrArg Hom.hom
    ((wittVectorConstantCoeff p R).naturality f.hom)).toLinearMap.rTensor Q z)
  simp only [CommAlgCat.hom_comp, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp,
    LinearMap.comp_apply] at hcoeff
  let f' := ((CommAlgCat.restrictScalars (WittVector.constantCoeff : 𝕎 R →+* R)).map f.hom).hom
  refine Iff.trans (iff_of_eq ?_)
    (Grassmannian.rTensor_mem_map_iff_of_injective (R := 𝕎 R) (M := Q) (f := f') hf)
  exact (congrArg (_ ∈ Grassmannian.toSubmodule ·) hnat).trans
    (congrArg (· ∈ (Grassmannian.map f' _).toSubmodule) hcoeff)

/-- Points of the Grassmannian of a finite `W(R)`-module extend from the field of fractions `T` of
a perfect valuation ring `V` to `V`. -/
private theorem surjective_grassmannian_map_perfectStructureMap [Module.Finite (𝕎 R) Q] {k : ℕ}
    {V : PerfectFpAlgCat.{u} p R} (T : PerfectFpAlgCat.{u} p V.obj)
    [IsDomain V.obj] [ValuationRing V.obj] [IsFractionRing V.obj T.obj] :
    Surjective (((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙
      CommAlgCat.restrictScalars WittVector.constantCoeff ⋙
        Grassmannian.functor (R := 𝕎 R) (M := Q) k).map (perfectStructureMap T)) := by
  intro N
  let F := (isPerfectFpAlgebra.{u} (R := R) p).ι ⋙
    CommAlgCat.restrictScalars (WittVector.constantCoeff : 𝕎 R →+* R)
  let V' := F.obj V
  let T' := F.obj ((perfectRestrictScalars (algebraMap R V.obj)).obj T)
  let f : V' →ₐ[𝕎 R] T' := (F.map (perfectStructureMap T)).hom
  let _ : Algebra V' T' := f.toRingHom.toAlgebra
  have : IsScalarTower (𝕎 R) V' T' := .of_algebraMap_eq' f.comp_algebraMap.symm
  -- The rings underlying `V'` and `T'` are `V` and `T`.
  have : IsDomain V' := inferInstanceAs (IsDomain V.obj)
  have : ValuationRing V' := inferInstanceAs (ValuationRing V.obj)
  have hf : f.toRingHom = algebraMap V.obj T.obj :=
    RingHom.ext fun s ↦ perfectStructureMap_hom_hom_apply T s
  have : IsFractionRing V' T' := by
    have h : IsFractionRing V.obj T.obj := inferInstance
    rw [← toAlgebra_algebraMap (R := V.obj) (S := T.obj), ← hf] at h
    exact h
  let _ : Field T' := IsFractionRing.toField V'
  obtain ⟨N₀, hN₀⟩ :=
    Grassmannian.exists_map_eq_of_valuationRing (R := 𝕎 R) (M := Q) (V := V') (K := T') N
  exact ⟨N₀, hN₀⟩

attribute [local instance] WittVector.mapAlgebra in
/-- Let `K` be a `W(V)`-submodule of `W(V) ⊗ Q`, and suppose that some additive map out of
`W(T) ⊗ K` sends `b ⊗ x` to `b` times the image of `x` in `W(T) ⊗ Q`. If `W(V) ⊗ Q → W(T) ⊗ Q` is
injective, then so is `W(V) ⊗ K → W(T) ⊗ K`. -/
private theorem rTensor_perfectStructureMap_self_injective {V : PerfectFpAlgCat.{u} p R}
    (T : PerfectFpAlgCat.{u} p V.obj)
    (hQ : Injective
      (((wittVector p R).map (perfectStructureMap T).hom).hom.toLinearMap.rTensor Q))
    {K : Submodule (𝕎 V.obj) (𝕎 V.obj ⊗[𝕎 R] Q)}
    (u : (wittVector p V.obj).obj T.obj ⊗[𝕎 V.obj] K →+
      (wittVector p R).obj ((perfectRestrictScalars (algebraMap R V.obj)).obj T).obj ⊗[𝕎 R] Q)
    (hu : ∀ (b : (wittVector p R).obj ((perfectRestrictScalars (algebraMap R V.obj)).obj T).obj) x,
      u (b ⊗ₜ x) =
        b • ((wittVector p R).map (perfectStructureMap T).hom).hom.toLinearMap.rTensor Q x.val) :
    Injective (((wittVector p V.obj).map
      (perfectStructureMap (S := PerfectFpAlgCat.self V) T).hom).hom.toLinearMap.rTensor K) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  -- Every element of `W(V) ⊗[W(V)] K` is of the form `1 ⊗ₜ x`.
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective (𝕎 V.obj) K
    ((wittVector p V.obj).obj (PerfectFpAlgCat.self V).obj)
    (bijective_algebraMap_wittVector_obj_of p).2 z
  have hx : (1 : (wittVector p V.obj).obj T.obj) ⊗ₜ[𝕎 V.obj] x = 0 := by
    have h := (LinearMap.rTensor_tmul K _ x 1).symm.trans hz
    rwa [AlgHom.toLinearMap_apply, map_one] at h
  have hx' := (hu 1 x).symm.trans ((congrArg u hx).trans (map_zero u))
  rw [one_smul] at hx'
  rw [Subtype.ext (a1 := x) (a2 := 0) (hQ (hx'.trans (map_zero _).symm)), map_zero]

variable (μ) in
/-- **The valuative criterion for the Demazure functor.** Let `Q` be a finite `W(R)`-module, `V` a
perfect `R`-algebra which is a valuation ring and `T` its field of fractions. If
`W(V) ⊗ Q → W(T) ⊗ Q` is injective, then every filtration in `Dem_μ(Q)(T)` extends to `V`. -/
theorem surjective_wittDemazureFunctor_map_perfectStructureMap [Module.Finite (𝕎 R) Q]
    {V : PerfectFpAlgCat.{u} p R} (T : PerfectFpAlgCat.{u} p V.obj)
    [IsDomain V.obj] [ValuationRing V.obj] [IsFractionRing V.obj T.obj]
    (hQ : Injective
      (((wittVector p R).map (perfectStructureMap T).hom).hom.toLinearMap.rTensor Q)) :
    Surjective ((wittDemazureFunctor p μ Q).map (perfectStructureMap T)) := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ j, μ j ≤ n := ⟨univ.sup μ, fun j ↦ le_sup (mem_univ j)⟩
  induction n generalizing μ R Q with
  | zero =>
    -- A module with a filtration of type zero vanishes.
    have hμ (j) : μ j = 0 := Nat.le_zero.1 (hn j)
    intro y
    have hT := Ideal.DemazureFiltration.subsingleton_of_forall_eq_zero y hμ
    have := @Injective.subsingleton _ _ _ hQ hT
    obtain ⟨x⟩ := (Ideal.DemazureFiltration.nonempty_iff_of_forall_eq_zero
      (I := (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) ((wittVector p R).obj V.obj))) hμ).2
        this
    exact ⟨x, Ideal.DemazureFiltration.ext fun i ↦ Subsingleton.elim _ _⟩
  | succ n ih =>
    intro y
    -- Extend the first step of `y` to a point `g` over `V`; then `y` is a point of the fibre.
    obtain ⟨g, hg⟩ := surjective_grassmannian_map_perfectStructureMap T
      ((wittDemazureToGrassmannian p μ Q).app _ y)
    obtain ⟨K, -, hfin, j, hj, hu⟩ := exists_isFiber_wittDemazureToGrassmannian V g
    have := hfin inferInstance
    obtain ⟨z, rfl⟩ := hj.mem_range_iff.2 hg.symm
    -- Regard `T` as an algebra over `V`, itself regarded as an algebra over `V`.
    let κ : (perfectRestrictScalars (algebraMap V.obj V.obj)).obj T ≅ T :=
      ObjectProperty.isoMk _
        ((RingHom.commAlgCatRestrictScalarsId (algebraMap V.obj V.obj) rfl).app T.obj)
    let σ := perfectStructureMap (S := PerfectFpAlgCat.self V) T
    have : IsDomain (PerfectFpAlgCat.self V).obj := inferInstanceAs (IsDomain V.obj)
    have : ValuationRing (PerfectFpAlgCat.self V).obj := inferInstanceAs (ValuationRing V.obj)
    have : IsFractionRing (PerfectFpAlgCat.self V).obj T.obj :=
      inferInstanceAs (IsFractionRing V.obj T.obj)
    have hinj : Injective (((wittVector p V.obj).map σ.hom).hom.toLinearMap.rTensor K) := by
      obtain ⟨u, hu, -⟩ := hu T
      exact rTensor_perfectStructureMap_self_injective T hQ u hu
    obtain ⟨z₀, hz₀⟩ := ih (μ := μ - 1) (V := PerfectFpAlgCat.self V) T hinj
      (fun i ↦ Nat.sub_le_iff_le_add.2 (hn i)) ((wittDemazureFunctor p (μ - 1) K).map κ.inv z)
    have hz₀' : (wittDemazureFunctor p (μ - 1) K).map (σ ≫ κ.hom) z₀ = z := by
      rw [Functor.map_comp_apply, hz₀, ← Functor.map_comp_apply, Iso.inv_hom_id,
        Functor.map_id_apply]
    refine ⟨(wittDemazureFunctor p μ Q).map
      (inv (perfectStructureMap (PerfectFpAlgCat.self V))) (j.app _ z₀), ?_⟩
    rw [← Functor.map_comp_apply, ← perfectStructureMap_comp_map (σ ≫ κ.hom),
      IsIso.inv_hom_id_assoc, ← hz₀']
    exact (NatTrans.naturality_apply j (σ ≫ κ.hom) z₀).symm

/-- Over a field `k`, an injective map `S → T` of perfect `k`-algebras of characteristic `p` induces
an injective map `W(S) ⊗ Q → W(T) ⊗ Q` for every `W(k)`-module `Q`. -/
theorem rTensor_wittVector_map_injective {k : Type u} [Field k] {S T : PerfectFpAlgCat.{u} p k}
    {f : S ⟶ T} (hf : Injective f.hom.hom) (Q : Type*) [AddCommGroup Q] [Module (𝕎 k) Q] :
    Injective (((wittVector p k).map f.hom).hom.toLinearMap.rTensor Q) := by
  have := S.property.perfectRing
  exact WittVector.rTensor_injective_of_eq_map S.property.natCast_eq_zero
    (f := (f.hom.hom : S.obj →+* T.obj)) hf (g := ((wittVector p k).map f.hom).hom.toLinearMap)
    (wittVector_map_hom_apply p f.hom) Q

end TauCeti.AffineGrassmannian
