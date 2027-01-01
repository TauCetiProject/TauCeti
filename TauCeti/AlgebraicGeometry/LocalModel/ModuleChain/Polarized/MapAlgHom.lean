/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.MapAlgHom
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.Chain
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.MapValue

/-!
# Extension of scalars of isomorphisms of polarized chains along maps of algebras

Let `M` and `N` be polarized chains of modules over an `O`-algebra `R`, for a PEL datum, with
values in lines `L` and `L'`. For a homomorphism `g : S → S'` of `R`-algebras, an isomorphism
`S ⊗ M ≃ S ⊗ N` of polarized chains over `S` extends to an isomorphism `S' ⊗ M ≃ S' ⊗ N` over `S'`:
on the modules it is the extension of scalars `TauCeti.ELDatum.PeriodicSystem.Iso.mapAlgHom` of the
isomorphism of chains, and on the lines the extension of scalars
`LinearEquiv.mapValue` of the similitude factor `S ⊗ L ≃ S ⊗ L'`. So the isomorphisms
between the extensions of scalars of `M` and `N` form a functor of the `R`-algebra `S`, and an
isomorphism `S ⊗ M ≃ S ⊗ N` has a value `M ≃ N` at every `R`-point `S → R`.

## Main definitions

* `TauCeti.PELDatum.PolarizedModuleChain.Iso.mapAlgHom g e`: the extension of scalars along `g` of
  an isomorphism `e : S ⊗ M ≃ S ⊗ N`, and
  `TauCeti.PELDatum.PolarizedModuleChain.Iso.mapAlgHomMonoidHom M g`: for automorphisms, as a
  homomorphism of groups.
* `TauCeti.PELDatum.PolarizedModuleChain.Iso.ofPoint g e`: the value `M ≃ N` of an isomorphism
  `e : S ⊗ M ≃ S ⊗ N` at an `R`-point `g : S → R`.

## Main results

* `TauCeti.PELDatum.Polarization.baseChange_pairing_baseChangeMap`: the extensions of scalars of a
  polarization are compatible with the maps `s ⊗ m ↦ g s ⊗ m` and `s ⊗ l ↦ g s ⊗ l`.
* `TauCeti.PELDatum.Polarization.baseChange_pairing_mapAlgHom_equiv`: the extensions of scalars
  along `g` of isomorphisms carrying one polarization to another still do so.
* `TauCeti.PELDatum.PolarizedModuleChain.Iso.ofPoint_baseChange`: the value at every `R`-point of
  the extension of scalars of `e : M ≃ N` is `e`.
* `TauCeti.PELDatum.PolarizedModuleChain.Iso.baseChange_ofPoint`: the extension of scalars to `S'`
  of the value of `e` at `g : S → R` is the extension of scalars of `e` along `S → R → S'`.
* `TauCeti.PELDatum.PolarizedModuleChain.Iso.ofPoint_mapAlgHom`, `ofPoint_refl`, `ofPoint_symm`,
  `ofPoint_trans`: taking values at points is compatible with extension of scalars and with the
  groupoid operations.
* `TauCeti.PELDatum.PolarizedModuleChain.Iso.lineEquiv_ofPoint_apply`,
  `lineEquiv_ofPoint_symm_apply`: the value at a point and its inverse on the line.
-/

public section

noncomputable section

open TensorProduct

universe u v v' v'' w w' w'' x x' x''

namespace TauCeti.PELDatum

open ELDatum ELDatum.PeriodicSystem

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]
  {S : Type v} [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S]
  {S' : Type v'} [CommRing S'] [Algebra O S'] [Algebra R S'] [IsScalarTower O R S']
  {S'' : Type v''} [CommRing S''] [Algebra O S''] [Algebra R S''] [IsScalarTower O R S'']

namespace Polarization

variable {P : PeriodicSystem.{u, w} D.toELDatum R} {Q : PeriodicSystem.{u, w'} D.toELDatum R}
  [∀ Λ, Module.Finite R (P.obj Λ)] [∀ Λ, Module.Projective R (P.obj Λ)]
  [∀ Λ, Module.Finite R (Q.obj Λ)] [∀ Λ, Module.Projective R (Q.obj Λ)]
  {L : Type x} [AddCommGroup L] [Module R L] {L' : Type x'} [AddCommGroup L'] [Module R L']

/-- The extensions of scalars of a polarization are compatible with the maps `s ⊗ m ↦ g s ⊗ m` and
`s ⊗ l ↦ g s ⊗ l`, for a homomorphism `g : S → S'` of `R`-algebras. -/
@[simp]
theorem baseChange_pairing_baseChangeMap (ψ : D.Polarization P L) (g : S →ₐ[R] S')
    (Λ : D.Lattice) (x : (P.baseChange S).obj Λ) (y : (P.baseChange S).obj (D.dual Λ)) :
    (ψ.baseChange S').pairing Λ (P.baseChangeMap g Λ x) (P.baseChangeMap g (D.dual Λ) y) =
      g.toLinearMap.rTensor L ((ψ.baseChange S).pairing Λ x y) := by
  induction x using baseChange_induction with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | smul s m =>
    induction y using baseChange_induction with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | smul t n => simp [smul_tmul', mul_comm]

/-- If an isomorphism `e : S ⊗ P ≃ S ⊗ Q` of periodic systems and an isomorphism
`u : S ⊗ L ≃ S ⊗ L'` carry the extension of scalars of `ψ` to that of `φ`, then so do their
extensions of scalars along a homomorphism `g : S → S'` of `R`-algebras. -/
theorem baseChange_pairing_mapAlgHom_equiv (ψ : D.Polarization P L) (φ : D.Polarization Q L')
    {e : (P.baseChange S).Iso (Q.baseChange S)} {u : S ⊗[R] L ≃ₗ[S] S ⊗[R] L'}
    (h : ∀ Λ m n, (φ.baseChange S).pairing Λ (e.equiv Λ m) (e.equiv (D.dual Λ) n) =
      u ((ψ.baseChange S).pairing Λ m n))
    (g : S →ₐ[R] S') (Λ : D.Lattice) (m : (P.baseChange S').obj Λ)
    (n : (P.baseChange S').obj (D.dual Λ)) :
    (φ.baseChange S').pairing Λ ((e.mapAlgHom g).equiv Λ m) ((e.mapAlgHom g).equiv (D.dual Λ) n) =
      u.mapValue g ((ψ.baseChange S').pairing Λ m n) := by
  induction m using baseChange_induction with
  | add m m' hm hm' => simp only [map_add, LinearMap.add_apply, hm, hm']
  | smul s m =>
    induction n using baseChange_induction with
    | add n n' hn hn' => simp only [map_add, hn, hn']
    | smul t n =>
      -- both sides are `s t` times the image under `g ⊗ id` of `u (1 ⊗ (m, n))`
      have h' := congrArg (g.toLinearMap.rTensor L')
        (h Λ (P.toBaseChange S Λ m) (P.toBaseChange S (D.dual Λ) n))
      rw [← baseChange_pairing_baseChangeMap, baseChange_pairing_toBaseChange] at h'
      simp [h']

end Polarization

namespace PolarizedModuleChain

variable [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule]

namespace Iso

variable {M : PolarizedModuleChain.{u, w, x} D R} {N : PolarizedModuleChain.{u, w', x'} D R}
  {T : PolarizedModuleChain.{u, w'', x''} D R}

/-- The extension of scalars along a homomorphism `g : S → S'` of `R`-algebras of an isomorphism
`e : S ⊗ M ≃ S ⊗ N` of polarized chains. -/
def mapAlgHom (g : S →ₐ[R] S') (e : (M.baseChange S).Iso (N.baseChange S)) :
    (M.baseChange S').Iso (N.baseChange S') where
  toIso := e.toIso.mapAlgHom g
  lineEquiv := e.lineEquiv.mapValue g
  -- the polarizations of the extended chains are the extensions of scalars of those of `M` and `N`
  -- by definition (`baseChange_polarization`)
  pairing_equiv :=
    M.polarization.baseChange_pairing_mapAlgHom_equiv N.polarization e.pairing_equiv g

@[simp]
theorem toIso_mapAlgHom (g : S →ₐ[R] S') (e : (M.baseChange S).Iso (N.baseChange S)) :
    (e.mapAlgHom g).toIso = e.toIso.mapAlgHom g :=
  (rfl)

@[simp]
theorem lineEquiv_mapAlgHom (g : S →ₐ[R] S') (e : (M.baseChange S).Iso (N.baseChange S)) :
    (e.mapAlgHom g).lineEquiv = e.lineEquiv.mapValue g :=
  (rfl)

@[simp]
theorem mapAlgHom_algHomId (e : (M.baseChange S).Iso (N.baseChange S)) :
    e.mapAlgHom (.id R S) = e :=
  -- the lines of the extended chains are tensor products by definition, here and below
  ext_toIso (PeriodicSystem.Iso.mapAlgHom_algHomId e.toIso)
    (LinearEquiv.mapValue_id e.lineEquiv)

@[simp]
theorem mapAlgHom_mapAlgHom (g : S →ₐ[R] S') (g' : S' →ₐ[R] S'')
    (e : (M.baseChange S).Iso (N.baseChange S)) :
    (e.mapAlgHom g).mapAlgHom g' = e.mapAlgHom (g'.comp g) :=
  ext_toIso (PeriodicSystem.Iso.mapAlgHom_mapAlgHom g g' e.toIso)
    (LinearEquiv.mapValue_comp g g' e.lineEquiv).symm

@[simp]
theorem mapAlgHom_refl (g : S →ₐ[R] S') :
    (refl (M.baseChange S)).mapAlgHom g = refl (M.baseChange S') :=
  ext_toIso (PeriodicSystem.Iso.mapAlgHom_refl g) (LinearEquiv.mapValue_refl g)

@[simp]
theorem mapAlgHom_symm (g : S →ₐ[R] S') (e : (M.baseChange S).Iso (N.baseChange S)) :
    e.symm.mapAlgHom g = (e.mapAlgHom g).symm :=
  ext_toIso (PeriodicSystem.Iso.mapAlgHom_symm g e.toIso) (LinearEquiv.mapValue_symm g e.lineEquiv)

@[simp]
theorem mapAlgHom_trans (g : S →ₐ[R] S') (e : (M.baseChange S).Iso (N.baseChange S))
    (e' : (N.baseChange S).Iso (T.baseChange S)) :
    (e.trans e').mapAlgHom g = (e.mapAlgHom g).trans (e'.mapAlgHom g) :=
  ext_toIso (PeriodicSystem.Iso.mapAlgHom_trans g e.toIso e'.toIso)
    (LinearEquiv.mapValue_trans g e.lineEquiv e'.lineEquiv)

@[simp]
theorem mapAlgHom_one (g : S →ₐ[R] S') :
    (1 : (M.baseChange S).Iso (M.baseChange S)).mapAlgHom g = 1 := by
  rw [one_def, one_def, mapAlgHom_refl]

@[simp]
theorem mapAlgHom_mul (g : S →ₐ[R] S') (e e' : (M.baseChange S).Iso (M.baseChange S)) :
    (e * e').mapAlgHom g = e.mapAlgHom g * e'.mapAlgHom g := by
  rw [mul_def, mul_def, mapAlgHom_trans]

@[simp]
theorem mapAlgHom_inv (g : S →ₐ[R] S') (e : (M.baseChange S).Iso (M.baseChange S)) :
    e⁻¹.mapAlgHom g = (e.mapAlgHom g)⁻¹ := by
  rw [inv_def, inv_def, mapAlgHom_symm]

@[simp]
theorem mapAlgHom_baseChange (g : S →ₐ[R] S') (e : M.Iso N) :
    (e.baseChange S).mapAlgHom g = e.baseChange S' :=
  ext_toIso (PeriodicSystem.Iso.mapAlgHom_baseChange g e.toIso)
    (LinearEquiv.mapValue_baseChange g e.lineEquiv)

variable (M) in
/-- Extension of scalars along `g : S → S'`, as a homomorphism between the groups of automorphisms
of `S ⊗ M` and of `S' ⊗ M`. -/
def mapAlgHomMonoidHom (g : S →ₐ[R] S') :
    (M.baseChange S).Iso (M.baseChange S) →* (M.baseChange S').Iso (M.baseChange S') where
  toFun := mapAlgHom g
  map_one' := mapAlgHom_one g
  map_mul' := mapAlgHom_mul g

@[simp]
theorem mapAlgHomMonoidHom_apply (g : S →ₐ[R] S') (e : (M.baseChange S).Iso (M.baseChange S)) :
    mapAlgHomMonoidHom M g e = e.mapAlgHom g :=
  (rfl)

/-- On the vectors `1 ⊗ l` of the line, the extension of scalars of `e` along `g` is the image under
`g ⊗ id` of `e (1 ⊗ l)`. -/
theorem lineEquiv_mapAlgHom_one_tmul (g : S →ₐ[R] S') (e : (M.baseChange S).Iso (N.baseChange S))
    (l : M.line) :
    (e.mapAlgHom g).lineEquiv (1 ⊗ₜ[R] l) =
      g.toLinearMap.rTensor N.line (e.lineEquiv (1 ⊗ₜ[R] l)) :=
  -- the lines of the extended chains are tensor products by definition
  (LinearEquiv.mapValue_apply g e.lineEquiv _).trans <|
    (LinearMap.mapValue_tmul g e.lineEquiv.toLinearMap 1 l).trans (one_smul S' _)

/-- The extension of scalars of `e` along `g` commutes with `g ⊗ id` on the lines. -/
theorem lineEquiv_mapAlgHom_rTensor (g : S →ₐ[R] S') (e : (M.baseChange S).Iso (N.baseChange S))
    (x : S ⊗[R] M.line) :
    (e.mapAlgHom g).lineEquiv (g.toLinearMap.rTensor M.line x) =
      g.toLinearMap.rTensor N.line (e.lineEquiv x) :=
  -- the lines of the extended chains are tensor products by definition
  (LinearEquiv.mapValue_apply g e.lineEquiv _).trans <|
    LinearMap.mapValue_rTensor_apply g e.lineEquiv.toLinearMap x

/-- The isomorphism `M ≃ N` which is the value of an isomorphism `e : S ⊗ M ≃ S ⊗ N` at an
`R`-point `g : S → R` of the `R`-algebra `S`. -/
def ofPoint (g : S →ₐ[R] R) (e : (M.baseChange S).Iso (N.baseChange S)) : M.Iso N :=
  M.baseChangeSelfIso.symm.trans ((e.mapAlgHom g).trans N.baseChangeSelfIso)

@[simp]
theorem toIso_ofPoint (g : S →ₐ[R] R) (e : (M.baseChange S).Iso (N.baseChange S)) :
    (ofPoint g e).toIso = PeriodicSystem.Iso.ofPoint g e.toIso :=
  -- both sides send `m` to the image of `e (1 ⊗ m)` under `S ⊗ N_Λ → R ⊗ N_Λ ≃ N_Λ`; the
  -- isomorphism of chains of `ofPoint g e` is a composite by definition
  PeriodicSystem.Iso.ext <| funext fun Λ ↦ DFunLike.ext _ _ fun m ↦
    (congrArg (N.toPeriodicSystem.baseChangeSelfIso.equiv Λ) <|
      (congrArg ((e.toIso.mapAlgHom g).equiv Λ)
        (M.toPeriodicSystem.baseChangeSelfIso_equiv_symm_apply Λ m)).trans
          (PeriodicSystem.Iso.mapAlgHom_equiv_toBaseChange g e.toIso Λ m)).trans
      (PeriodicSystem.Iso.ofPoint_equiv_apply g e.toIso Λ m).symm

/-- The value of `e` at an `R`-point `g` acts on the line by `l ↦ g (e (1 ⊗ l))`. -/
@[simp]
theorem lineEquiv_ofPoint_apply (g : S →ₐ[R] R) (e : (M.baseChange S).Iso (N.baseChange S))
    (l : M.line) :
    (ofPoint g e).lineEquiv l =
      TensorProduct.lid R N.line (g.toLinearMap.rTensor N.line (e.lineEquiv (1 ⊗ₜ[R] l))) :=
  -- the isomorphism of lines is the composite of `L ≃ R ⊗ L`, of the extension of scalars of `e`
  -- along `g` and of `R ⊗ L' ≃ L'` by definition of `ofPoint`
  congrArg (TensorProduct.lid R N.line) <|
    (congrArg (e.mapAlgHom g).lineEquiv (TensorProduct.lid_symm_apply l)).trans
      (lineEquiv_mapAlgHom_one_tmul g e l)

/-- The value at an `R`-point `g` of the extension of scalars of `e : M ≃ N` is `e`. -/
@[simp]
theorem ofPoint_baseChange (g : S →ₐ[R] R) (e : M.Iso N) : ofPoint g (e.baseChange S) = e := by
  refine ext_toIso (by simp) (LinearEquiv.ext fun l ↦ (lineEquiv_ofPoint_apply g _ l).trans ?_)
  -- the isomorphism of lines of `e.baseChange S` is `e.lineEquiv.baseChange R S` by definition
  refine (congrArg (fun z : S ⊗[R] N.line ↦
    TensorProduct.lid R N.line (g.toLinearMap.rTensor N.line z))
      (LinearEquiv.baseChange_tmul (e := e.lineEquiv) (a := (1 : S)) (m := l))).trans ?_
  simp

/-- The extension of scalars to `S'` of the value of `e` at an `R`-point `g : S → R` is the
extension of scalars of `e` along the composite `S → R → S'`. -/
@[simp]
theorem baseChange_ofPoint (g : S →ₐ[R] R) (e : (M.baseChange S).Iso (N.baseChange S)) :
    (ofPoint g e).baseChange S' = e.mapAlgHom ((Algebra.ofId R S').comp g) := by
  refine ext_baseChange (fun Λ m ↦ ?_) fun l ↦ ?_
  · have h := congrArg (fun e : (M.toPeriodicSystem.baseChange S').Iso _ ↦
      e.equiv Λ (M.toBaseChange S' Λ m))
      (PeriodicSystem.Iso.baseChange_ofPoint (S' := S') g e.toIso)
    rw [← toIso_ofPoint] at h
    -- the isomorphisms of chains of the extended isomorphisms are those of `h` by definition
    exact h
  -- both sides are images of `e (1 ⊗ l)`, along `S → R` and `R → S'` and along the composite
  refine ((LinearEquiv.baseChange_tmul ..).trans ?_).trans
    (lineEquiv_mapAlgHom_one_tmul ((Algebra.ofId R S').comp g) e l).symm
  have key (z : S ⊗[R] N.line) : 1 ⊗ₜ[R] TensorProduct.lid R N.line
      (g.toLinearMap.rTensor N.line z) =
        ((Algebra.ofId R S').comp g).toLinearMap.rTensor N.line z := by
    induction z with
    | add z z' hz hz' => simp only [map_add, tmul_add, hz, hz']
    | tmul s l => simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
  rw [lineEquiv_ofPoint_apply]
  exact key _

/-- The value at an `R`-point `g'` of the extension of scalars of `e` along `g` is the value of `e`
at the composite `S → S' → R`. -/
@[simp]
theorem ofPoint_mapAlgHom (g : S →ₐ[R] S') (g' : S' →ₐ[R] R)
    (e : (M.baseChange S).Iso (N.baseChange S)) :
    ofPoint g' (e.mapAlgHom g) = ofPoint (g'.comp g) e := by
  simp [ofPoint]

@[simp]
theorem ofPoint_refl (g : S →ₐ[R] R) : ofPoint g (refl (M.baseChange S)) = refl M := by
  simp [ofPoint]

@[simp]
theorem ofPoint_symm (g : S →ₐ[R] R) (e : (M.baseChange S).Iso (N.baseChange S)) :
    ofPoint g e.symm = (ofPoint g e).symm := by
  simp [ofPoint]

/-- The inverse of the value of `e` at an `R`-point `g` acts on the line by
`l ↦ g (e⁻¹ (1 ⊗ l))`. -/
@[simp]
theorem lineEquiv_ofPoint_symm_apply (g : S →ₐ[R] R) (e : (M.baseChange S).Iso (N.baseChange S))
    (l : N.line) :
    (ofPoint g e).lineEquiv.symm l =
      TensorProduct.lid R M.line (g.toLinearMap.rTensor M.line (e.lineEquiv.symm (1 ⊗ₜ[R] l))) := by
  rw [← symm_lineEquiv, ← ofPoint_symm, lineEquiv_ofPoint_apply, symm_lineEquiv]

@[simp]
theorem ofPoint_trans (g : S →ₐ[R] R) (e : (M.baseChange S).Iso (N.baseChange S))
    (e' : (N.baseChange S).Iso (T.baseChange S)) :
    ofPoint g (e.trans e') = (ofPoint g e).trans (ofPoint g e') := by
  simp [ofPoint]

@[simp]
theorem ofPoint_one (g : S →ₐ[R] R) :
    ofPoint g (1 : (M.baseChange S).Iso (M.baseChange S)) = 1 := by
  rw [one_def, one_def, ofPoint_refl]

@[simp]
theorem ofPoint_mul (g : S →ₐ[R] R) (e e' : (M.baseChange S).Iso (M.baseChange S)) :
    ofPoint g (e * e') = ofPoint g e * ofPoint g e' := by
  rw [mul_def, mul_def, ofPoint_trans]

@[simp]
theorem ofPoint_inv (g : S →ₐ[R] R) (e : (M.baseChange S).Iso (M.baseChange S)) :
    ofPoint g e⁻¹ = (ofPoint g e)⁻¹ := by
  rw [inv_def, inv_def, ofPoint_symm]

end Iso

end PolarizedModuleChain

end TauCeti.PELDatum
