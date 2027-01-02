/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Points

/-!
# The Tate module of a Barsotti–Tate group

Let `G = (Gᵥ)` be a Barsotti–Tate group over a scheme `S`, and let `Z` be a scheme over `S`, for
example the spectrum of a geometric point of `S`. The Tate module of `G` at `Z` is the Tate module
`T_p(G(Z))` of the group `G(Z)` of `Z`-valued points. Since `Gᵥ(Z)` is the `p ^ v`-torsion of
`G(Z)`, it is the inverse limit `T_p(G) = lim_v Gᵥ(Z)` along the multiplications by `p` from
`Gᵥ₊₁` to `Gᵥ`. It is a `ℤ_p`-module, functorial in `G` and in `Z`, and compatible with base change.

## Main definitions

* `TauCeti.AlgebraicGeometry.BarsottiTate.tateModule G Z`: the Tate module.
* `TauCeti.AlgebraicGeometry.BarsottiTate.tateProj v`: the projection from the Tate module to
  `Gᵥ(Z)`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.tateModuleMk`: the element of the Tate module given by a
  compatible system of points of the levels.
* `TauCeti.AlgebraicGeometry.BarsottiTate.tateMap f`: the `ℤ_p`-linear map of Tate modules of a
  homomorphism `f : G ⟶ H`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.tatePrecomp t`: the `ℤ_p`-linear map from the Tate module
  at `Z` to the one at `Z'` given by a morphism `t : Z' ⟶ Z`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.tateModuleBaseChangeEquiv`: the Tate module of a base
  change.

## References

* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.4.
* J. Stix, *A course on finite flat group schemes and `p`-divisible groups*, lecture notes,
  Heidelberg, 2012, §9.2.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.BarsottiTate

variable {S : Scheme.{u}} {p h h₁ h₂ h₃ : ℕ}

/-- **The Tate module `T_p(G)` of a Barsotti–Tate group** `G` over `S` at a scheme `Z` over `S`:
the Tate module of the group `G(Z)`. The classical case is that `Z` is the spectrum of a separably
closed field. -/
abbrev tateModule (G : BarsottiTate S p h) (Z : Over S) : Type u :=
  TateModule p (G.Points Z)

variable {G : BarsottiTate S p h} {Z : Over S}

/-! ### The Tate module as the inverse limit of the points of the levels -/

/-- The projection `T_p(G) → Gᵥ(Z)` from the Tate module to the points of a level. -/
noncomputable def tateProj (v : ℕ) : G.tateModule Z →+ Additive (Z ⟶ (G.level v).toOver) :=
  (Points.levelEquiv G Z v).symm.toAddMonoidHom.comp (TateModule.proj v)

/-- In `G(Z)`, the projection to the level `Gᵥ` is the `v`-th component of the Tate module. -/
@[simp]
theorem ofLevel_tateProj (v : ℕ) (x : G.tateModule Z) :
    Points.ofLevel v (tateProj v x) = (TateModule.proj v x : G.Points Z) := by
  simp [tateProj]

/-- The point of the level `Gᵥ` that corresponds to the `v`-th component of an element of the Tate
module is its projection to the level. -/
@[simp]
theorem levelEquiv_symm_proj (v : ℕ) (x : G.tateModule Z) :
    (Points.levelEquiv G Z v).symm (TateModule.proj v x) = tateProj v x := by
  rw [tateProj, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]

/-- The `p ^ v`-torsion point of `G` that corresponds to the projection to the level `Gᵥ` of an
element of the Tate module is its `v`-th component. -/
@[simp]
theorem levelEquiv_tateProj (v : ℕ) (x : G.tateModule Z) :
    Points.levelEquiv G Z v (tateProj v x) = TateModule.proj v x := by
  rw [← levelEquiv_symm_proj, AddEquiv.apply_symm_apply]

/-- The projection to the level `Gᵥ` is semilinear for the reduction `ℤ_p → ℤ / p ^ v`: a `p`-adic
integer acts on `Gᵥ(Z)` through an integer that is congruent to it modulo `p ^ v`. -/
@[simp]
theorem tateProj_smul [Fact p.Prime] (v : ℕ) (a : ℤ_[p]) (x : G.tateModule Z) :
    tateProj v (a • x) = (PadicInt.toZModPow v a).val • tateProj v x := by
  rw [← levelEquiv_symm_proj, ← levelEquiv_symm_proj, ← map_nsmul, TateModule.proj_smul,
    ← Nat.cast_smul_eq_nsmul (ZMod (p ^ v)), ZMod.natCast_zmod_val]

/-- **The projections `T_p(G) → Gᵥ(Z)` are compatible with multiplication by `p`** from `Gᵥ₊₁`
to `Gᵥ`. -/
@[simp]
theorem toMul_tateProj_succ_comp_mulP (v : ℕ) (x : G.tateModule Z) :
    (tateProj (v + 1) x).toMul ≫ (G.mulP v).hom.hom.hom = (tateProj v x).toMul := by
  refine Additive.ofMul.injective (Points.ofLevel_injective v ?_)
  simp only [Points.ofLevel_ofMul_comp_mulP, ofMul_toMul, ofLevel_tateProj,
    ← TateModule.proj_succ x v, tateModuleTransition_apply]

/-- Two elements of the Tate module agree if they have the same projection to every level. -/
@[ext]
theorem tateModule_ext {x y : G.tateModule Z} (hxy : ∀ v, tateProj v x = tateProj v y) : x = y :=
  TateModule.ext fun v ↦ Subtype.ext <| by rw [← ofLevel_tateProj, hxy, ofLevel_tateProj]

/-- **The Tate module is the inverse limit of the points of the levels**: a system of points
`yᵥ ∈ Gᵥ(Z)` compatible with the multiplications by `p` from `Gᵥ₊₁` to `Gᵥ` gives an element of the
Tate module. -/
noncomputable def tateModuleMk (y : ∀ v, Z ⟶ (G.level v).toOver)
    (hy : ∀ v, y (v + 1) ≫ (G.mulP v).hom.hom.hom = y v) : G.tateModule Z :=
  TateModule.mk (fun v ↦ Points.levelEquiv G Z v (.ofMul (y v))) fun v ↦ Subtype.ext <| by
    rw [tateModuleTransition_apply, Points.coe_levelEquiv, Points.coe_levelEquiv,
      ← Points.ofLevel_ofMul_comp_mulP, hy]

/-- The element of the Tate module given by a compatible system has the system as projections. -/
@[simp]
theorem tateProj_tateModuleMk (y : ∀ v, Z ⟶ (G.level v).toOver)
    (hy : ∀ v, y (v + 1) ≫ (G.mulP v).hom.hom.hom = y v) (v : ℕ) :
    tateProj v (tateModuleMk y hy) = .ofMul (y v) := by
  refine Points.ofLevel_injective v ?_
  rw [ofLevel_tateProj, tateModuleMk, TateModule.proj_mk, Points.coe_levelEquiv]

/-- An element of the Tate module is the one given by the system of its projections. -/
@[simp]
theorem tateModuleMk_tateProj (x : G.tateModule Z) :
    tateModuleMk (fun v ↦ (tateProj v x).toMul) (toMul_tateProj_succ_comp_mulP · x) = x := by
  ext v
  simp

/-! ### Functoriality in the Barsotti–Tate group -/

section Map

variable [Fact p.Prime] {H : BarsottiTate S p h₂} {K : BarsottiTate S p h₃}

variable (Z) in
/-- **The `ℤ_p`-linear map `T_p(G) → T_p(H)`** induced by a homomorphism `f : G ⟶ H` of
Barsotti–Tate groups, of any two heights. -/
noncomputable def tateMap {G : BarsottiTate S p h₁} (f : Hom G H) :
    G.tateModule Z →ₗ[ℤ_[p]] H.tateModule Z :=
  TateModule.mapLinearMap (Points.map Z f)

/-- The map of Tate modules is induced by the map of points. -/
theorem tateMap_apply {G : BarsottiTate S p h₁} (f : Hom G H) (x : G.tateModule Z) :
    tateMap Z f x = TateModule.map (Points.map Z f) x :=
  TateModule.mapLinearMap_apply _ x

/-- On the level `Gᵥ(Z)`, the map of Tate modules is composition with `fᵥ`. -/
@[simp]
theorem tateProj_tateMap {G : BarsottiTate S p h₁} (f : Hom G H) (v : ℕ) (x : G.tateModule Z) :
    tateProj v (tateMap Z f x) = .ofMul ((tateProj v x).toMul ≫ (f.level v).hom.hom.hom) := by
  refine Points.ofLevel_injective v ?_
  rw [← Points.map_ofLevel]
  simp only [ofLevel_tateProj, tateMap_apply, TateModule.proj_map, TateModule.levelMap_apply]

/-- The map of Tate modules is continuous. -/
theorem continuous_tateMap {G : BarsottiTate S p h₁} (f : Hom G H) :
    Continuous (tateMap Z f) :=
  (TateModule.continuous_map (Points.map Z f)).congr fun x ↦ (tateMap_apply f x).symm

/-- The identity of `G` induces the identity of its Tate module. -/
@[simp]
theorem tateMap_id : tateMap Z (𝟙 G) = LinearMap.id := by
  rw [tateMap, Points.map_id, TateModule.mapLinearMap_id]

/-- The composite of the maps of Tate modules induced by two homomorphisms, of any three heights, is
the map induced by their composite. -/
theorem tateMap_comp_tateMap {G : BarsottiTate S p h₁} (f : Hom G H) (g : Hom H K) :
    (tateMap Z g).comp (tateMap Z f) = tateMap Z (f.comp g) := by
  rw [tateMap, tateMap, tateMap, ← Points.map_comp_map, AddMonoidHom.tateModuleMapLinearMap_comp]

/-- The map induced by a composite of homomorphisms is the composite of the induced maps. -/
@[simp]
theorem tateMap_comp {G H K : BarsottiTate S p h} (f : G ⟶ H) (g : H ⟶ K) :
    tateMap Z (f ≫ g) = (tateMap Z g).comp (tateMap Z f) := by
  rw [tateMap_comp_tateMap, Hom.comp_eq_comp]

end Map

/-! ### Functoriality in the test scheme -/

section Precomp

variable [Fact p.Prime] {Z' Z'' : Over S}

/-- **The `ℤ_p`-linear map from the Tate module at `Z` to the Tate module at `Z'`** given by
composition of points with a morphism `t : Z' ⟶ Z` over `S`. -/
noncomputable def tatePrecomp (t : Z' ⟶ Z) : G.tateModule Z →ₗ[ℤ_[p]] G.tateModule Z' :=
  TateModule.mapLinearMap (Points.precomp t)

/-- The map `tatePrecomp t` of Tate modules is induced by the map `Points.precomp t` of points. -/
theorem tatePrecomp_apply (t : Z' ⟶ Z) (x : G.tateModule Z) :
    tatePrecomp t x = TateModule.map (Points.precomp t) x :=
  TateModule.mapLinearMap_apply _ x

/-- On the level `Gᵥ(Z)`, the map `tatePrecomp t` is composition with `t`. -/
@[simp]
theorem tateProj_tatePrecomp (t : Z' ⟶ Z) (v : ℕ) (x : G.tateModule Z) :
    tateProj v (tatePrecomp t x) = .ofMul (t ≫ (tateProj v x).toMul) := by
  refine Points.ofLevel_injective v ?_
  rw [← Points.precomp_ofLevel]
  simp only [ofLevel_tateProj, tatePrecomp_apply, TateModule.proj_map, TateModule.levelMap_apply]

/-- The map `tatePrecomp t` of Tate modules is continuous. -/
theorem continuous_tatePrecomp (t : Z' ⟶ Z) : Continuous (tatePrecomp (G := G) t) :=
  (TateModule.continuous_map (Points.precomp t)).congr fun x ↦ (tatePrecomp_apply t x).symm

/-- Composition with the identity of `Z` is the identity of the Tate module at `Z`. -/
@[simp]
theorem tatePrecomp_id : tatePrecomp (G := G) (𝟙 Z) = LinearMap.id := by
  rw [tatePrecomp, Points.precomp_id, TateModule.mapLinearMap_id]

/-- Composition with a composite of morphisms is the composite, in the opposite order, of the
compositions with the morphisms. -/
@[simp]
theorem tatePrecomp_comp (t : Z' ⟶ Z) (t' : Z'' ⟶ Z') :
    tatePrecomp (G := G) (t' ≫ t) = (tatePrecomp t').comp (tatePrecomp t) := by
  rw [tatePrecomp, tatePrecomp, tatePrecomp, Points.precomp_comp,
    AddMonoidHom.tateModuleMapLinearMap_comp]

/-- The maps of Tate modules given by a homomorphism of Barsotti–Tate groups and by a morphism of
test schemes commute. -/
theorem tateMap_tatePrecomp {H : BarsottiTate S p h₂} (f : Hom G H) (t : Z' ⟶ Z)
    (x : G.tateModule Z) :
    tateMap Z' f (tatePrecomp t x) = tatePrecomp t (tateMap Z f x) := by
  ext v
  simp

end Precomp

/-! ### Base change -/

section BaseChange

variable [Fact p.Prime] {T : Scheme.{u}} (s : T ⟶ S) {W W' : Over T}

variable (G W) in
/-- **The Tate module of a base change**: for `s : T ⟶ S` and a scheme `W` over `T`, the Tate module
at `W` of the base change of `G` along `s` is the Tate module of `G` at `W`, viewed over `S`. -/
noncomputable def tateModuleBaseChangeEquiv :
    (G.baseChange s).tateModule W ≃ₗ[ℤ_[p]] G.tateModule ((Over.map s).obj W) :=
  TateModule.mapLinearEquiv (Points.baseChangeEquiv G s W)

/-- The identification of the Tate module of a base change is induced by the identification of the
points of a base change. -/
theorem tateModuleBaseChangeEquiv_apply (x : (G.baseChange s).tateModule W) :
    tateModuleBaseChangeEquiv G s W x =
      TateModule.map (Points.baseChangeEquiv G s W).toAddMonoidHom x :=
  TateModule.mapLinearEquiv_apply _ x

/-- The inverse of the identification of the Tate module of a base change is induced by the inverse
of the identification of the points of a base change. -/
theorem tateModuleBaseChangeEquiv_symm_apply (x : G.tateModule ((Over.map s).obj W)) :
    (tateModuleBaseChangeEquiv G s W).symm x =
      TateModule.map (Points.baseChangeEquiv G s W).symm.toAddMonoidHom x := by
  rw [tateModuleBaseChangeEquiv, TateModule.mapLinearEquiv_symm, TateModule.mapLinearEquiv_apply]

/-- The identification of the Tate module of a base change is continuous. -/
theorem continuous_tateModuleBaseChangeEquiv : Continuous (tateModuleBaseChangeEquiv G s W) :=
  (TateModule.continuous_map _).congr fun x ↦ (tateModuleBaseChangeEquiv_apply s x).symm

/-- The inverse of the identification of the Tate module of a base change is continuous. -/
theorem continuous_tateModuleBaseChangeEquiv_symm :
    Continuous (tateModuleBaseChangeEquiv G s W).symm :=
  (TateModule.continuous_map _).congr fun x ↦ (tateModuleBaseChangeEquiv_symm_apply s x).symm

/-- On the levels, the identification of the Tate module of a base change is the identification of
the points of a base change. -/
@[simp]
theorem tateProj_tateModuleBaseChangeEquiv (v : ℕ) (x : (G.baseChange s).tateModule W) :
    tateProj v (tateModuleBaseChangeEquiv G s W x) =
      .ofMul ((G.level v).baseChangePointMulEquiv s W (tateProj v x).toMul) := by
  refine Points.ofLevel_injective v ?_
  rw [← Points.baseChangeEquiv_ofLevel]
  simp only [ofLevel_tateProj, tateModuleBaseChangeEquiv_apply, TateModule.proj_map,
    TateModule.levelMap_apply, AddEquiv.coe_toAddMonoidHom]

/-- On the levels, the inverse of the identification of the Tate module of a base change is the lift
of points of `G` to the base change. -/
@[simp]
theorem tateProj_tateModuleBaseChangeEquiv_symm (v : ℕ)
    (x : G.tateModule ((Over.map s).obj W)) :
    tateProj v ((tateModuleBaseChangeEquiv G s W).symm x) =
      .ofMul (((G.level v).baseChangePointMulEquiv s W).symm (tateProj v x).toMul) := by
  obtain ⟨x, rfl⟩ := (tateModuleBaseChangeEquiv G s W).surjective x
  simp

/-- The identification of the Tate module of a base change is natural in the Barsotti–Tate
group. -/
theorem tateModuleBaseChangeEquiv_tateMap {H : BarsottiTate S p h₂} (f : Hom G H)
    (x : (G.baseChange s).tateModule W) :
    tateModuleBaseChangeEquiv H s W (tateMap W (f.baseChange s) x) =
      tateMap _ f (tateModuleBaseChangeEquiv G s W x) := by
  ext v
  simp only [tateProj_tateModuleBaseChangeEquiv, tateProj_tateMap, toMul_ofMul,
    Hom.baseChange_level, FiniteFlatCommGroupScheme.baseChangePointMulEquiv_naturality_right]

/-- The identification of the Tate module of a base change is natural in the test scheme. -/
theorem tateModuleBaseChangeEquiv_tatePrecomp (t : W' ⟶ W) (x : (G.baseChange s).tateModule W) :
    tateModuleBaseChangeEquiv G s W' (tatePrecomp t x) =
      tatePrecomp ((Over.map s).map t) (tateModuleBaseChangeEquiv G s W x) := by
  ext v
  simp only [tateProj_tateModuleBaseChangeEquiv, tateProj_tatePrecomp, toMul_ofMul,
    FiniteFlatCommGroupScheme.baseChangePointMulEquiv_naturality_left]

end BaseChange

end TauCeti.AlgebraicGeometry.BarsottiTate
