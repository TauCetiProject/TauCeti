/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.IdempotentRetract
public import TauCeti.CategoryTheory.Preadditive.IdempotentKernel
public import TauCeti.LinearAlgebra.End.OrdinaryProjection.Basic

/-!
# Ordinary parts of complexes of finite modules and their homology

Let `C` be a homological complex of modules, each term finite as a set, and `T : C ⟶ C` a chain
endomorphism. Applying Hida's ordinary projector `Module.End.ordinaryProjection` in every degree
gives a chain map `HomologicalComplex.ordinaryProjection T`, because the differentials intertwine
the components of `T`. It is an idempotent commuting with `T`, natural in equivariant chain maps,
and it computes the ordinary part of homology: on `H_i(C)` it induces the ordinary projector of
the endomorphism `H_i(T)` (`HomologicalComplex.homologyMap_ordinaryProjection`).

Consequently, for any splitting `C ⇄ D` of the idempotent `e_T`, the inclusion of the summand
`D = C_ord` maps `H_i(C_ord)` isomorphically onto the ordinary part `H_i(C)_ord`
(`HomologicalComplex.range_homologyMap_eq_range_ordinaryProjection`). Likewise a splitting of
`𝟙 - e_T` identifies `H_i(C_nord)` with the non-ordinary part of `H_i(C)`
(`HomologicalComplex.range_homologyMap_eq_ker_ordinaryProjection`); the linear equivalences are
`CategoryTheory.Retract.homologyEquivRange` and `CategoryTheory.Retract.homologyEquivKer`. The
canonical summands are the kernels `C_ord = ker (𝟙 - e_T)` and `C_nord = ker e_T`
(`HomologicalComplex.ordinaryPart`, `HomologicalComplex.nonOrdinaryPart`), and
`C = C_ord ⊕ C_nord` (`HomologicalComplex.isoBiprodOrdinaryPart`). These summands, their retracts
and the decomposition are the kernel summands of the idempotent `e_T`
(`TauCeti.kernelIdSubRetract`, `TauCeti.kernelRetract`, `TauCeti.isoBiprodKernelOfIdempotent`).

The key point is that `e_T` agrees with the factorial power `T ^ n !` in degree `i` once `n` is
at least `|C_i|`, while `H_i(T) ^ n !` is the ordinary projector of `H_i(T)` once `n` is at least
`|H_i(C)|`; a chain map vanishing in degree `i` induces zero on `H_i`. No power of `T` need agree
with `e_T` in all degrees at once.

This is the finite-level form of Khare and Thorne's degreewise ordinary parts of complexes: over
an artinian local coefficient ring with finite residue field, finite modules are finite as sets,
so it applies to each layer `R ⧸ 𝔪 ^ n` of a complete local coefficient ring.

## Main definitions

* `HomologicalComplex.ordinaryProjection`: the degreewise ordinary projector of a chain
  endomorphism of a complex of finite modules.
* `HomologicalComplex.ordinaryPart` and `HomologicalComplex.nonOrdinaryPart`: the summands
  `C_ord` and `C_nord`, with retracts `HomologicalComplex.ordinaryRetract` and
  `HomologicalComplex.nonOrdinaryRetract` cut out by `e_T` and `𝟙 - e_T`.
* `HomologicalComplex.isoBiprodOrdinaryPart`: the decomposition `C ≅ C_ord ⊞ C_nord`.
* `HomologicalComplex.homologyOrdinaryPartEquiv` and
  `HomologicalComplex.homologyNonOrdinaryPartEquiv`: `H_i(C_ord) ≅ H_i(C)_ord` and
  `H_i(C_nord) ≅ H_i(C)_nord`.

## Main results

* `HomologicalComplex.ordinaryProjection_comp_ordinaryProjection`: `e_T` is idempotent.
* `HomologicalComplex.ordinaryProjection_comp_eq_comp_ordinaryProjection`: naturality of `e_T`
  for chain maps intertwining the endomorphisms.
* `HomologicalComplex.homologyMap_ordinaryProjection`: `H_i(e_T)` is the ordinary projector of
  `H_i(T)`.
* `HomologicalComplex.range_homologyMap_eq_range_ordinaryProjection` and
  `HomologicalComplex.range_homologyMap_eq_ker_ordinaryProjection`: the homology of the ordinary
  and non-ordinary summands of `C` are the ordinary and non-ordinary parts of the homology of `C`.

## References

* C. Khare and J. Thorne, *Potential automorphy and the Leopoldt conjecture*, §2.4, Lemma 2.11.
-/

public section

open CategoryTheory

namespace HomologicalComplex

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {C D : HomologicalComplex (ModuleCat R) c} [∀ i, Finite (C.X i)]

/-- The degreewise ordinary projector `e_T` of a chain endomorphism `T` of a complex of modules
that are finite as sets: in degree `i` it is the ordinary projector of `T.f i`, so it is the
projection of `C_i` onto the part where `T` is invertible along the part where `T` is
nilpotent. -/
noncomputable def ordinaryProjection (T : C ⟶ C) : C ⟶ C where
  f i := ModuleCat.ofHom (Module.End.ordinaryProjection (T.f i).hom)
  comm' i j _ := ModuleCat.hom_ext <| by
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    exact (Module.End.ordinaryProjection_comp_eq_comp_ordinaryProjection
      (congrArg ModuleCat.Hom.hom (T.comm i j)).symm).symm

/-- In degree `i`, the ordinary projector of `T` is the ordinary projector of `T.f i`. -/
@[simp]
theorem ordinaryProjection_f (T : C ⟶ C) (i : ι) :
    ((ordinaryProjection T).f i).hom = Module.End.ordinaryProjection (T.f i).hom :=
  (rfl)

/-- In degree `i`, the ordinary projector is the factorial power `T ^ n !` once `n` is at least
the cardinality of `C_i`. -/
theorem ordinaryProjection_f_eq_pow_factorial (T : C ⟶ C) {i : ι} {n : ℕ}
    (hn : Nat.card (C.X i) ≤ n) :
    (ordinaryProjection T).f i = (End.of T ^ n.factorial).asHom.f i :=
  ModuleCat.hom_ext <| by
    rw [ordinaryProjection_f, Module.End.ordinaryProjection_eq_pow_factorial hn, moduleCat_pow_f]

/-- The ordinary projector of the identity is the identity. -/
@[simp]
theorem ordinaryProjection_id : ordinaryProjection (𝟙 C) = 𝟙 C := by
  ext i : 2
  simp [ModuleCat.hom_id, ← Module.End.one_eq_id]

/-- The ordinary projector of the zero endomorphism is zero. -/
@[simp]
theorem ordinaryProjection_zero : ordinaryProjection (0 : C ⟶ C) = 0 := by
  ext i : 2
  simp

/-- The ordinary projector is idempotent. -/
@[reassoc (attr := simp)]
theorem ordinaryProjection_comp_ordinaryProjection (T : C ⟶ C) :
    ordinaryProjection T ≫ ordinaryProjection T = ordinaryProjection T := by
  ext i : 2
  simp only [comp_f, ModuleCat.hom_comp, ordinaryProjection_f]
  exact (Module.End.isIdempotentElem_ordinaryProjection (U := (T.f i).hom)).eq

/-- Naturality of the ordinary projector: a chain map intertwining chain endomorphisms of two
complexes of finite modules intertwines their ordinary projectors. -/
@[reassoc]
theorem ordinaryProjection_comp_eq_comp_ordinaryProjection [∀ i, Finite (D.X i)] {T : C ⟶ C}
    {T' : D ⟶ D} {f : C ⟶ D} (h : T ≫ f = f ≫ T') :
    ordinaryProjection T ≫ f = f ≫ ordinaryProjection T' := by
  ext i : 2
  simp only [comp_f, ModuleCat.hom_comp, ordinaryProjection_f]
  exact (Module.End.ordinaryProjection_comp_eq_comp_ordinaryProjection
    (congrArg ModuleCat.Hom.hom (congrArg (fun φ ↦ φ.f i) h)).symm).symm

/-- The ordinary projector of a chain endomorphism commutes with it. -/
@[reassoc]
theorem ordinaryProjection_comm (T : C ⟶ C) :
    ordinaryProjection T ≫ T = T ≫ ordinaryProjection T :=
  ordinaryProjection_comp_eq_comp_ordinaryProjection rfl

/-- The map induced on homology by the ordinary projector of `T` is the ordinary projector of
the map induced by `T`. -/
@[simp]
theorem homologyMap_ordinaryProjection (T : C ⟶ C) (i : ι) :
    (homologyMap (ordinaryProjection T) i).hom =
      Module.End.ordinaryProjection (homologyMap T i).hom := by
  let n := max (Nat.card (C.X i)) (Nat.card (C.homology i))
  -- `e_T` and `T ^ n !` agree in degree `i`, so they induce the same map on `H_i`.
  have h : homologyMap (ordinaryProjection T) i =
      homologyMap (End.of T ^ n.factorial).asHom i := by
    rw [← sub_eq_zero, ← homologyMap_sub]
    refine homologyMap_eq_zero_of_f_eq_zero _ i ?_
    rw [sub_f_apply, ordinaryProjection_f_eq_pow_factorial T (le_max_left _ _), sub_self]
  rw [h, Module.End.ordinaryProjection_eq_pow_factorial (le_max_right _ _),
    moduleCat_homologyMap_pow]

/-! ### The homology of the ordinary and non-ordinary summands -/

/-- If `D` is a retract of `C` cut out by the ordinary projector of `T`, so that `D` is the
ordinary summand `C_ord`, then the inclusion maps `H_i(D)` onto the ordinary part of `H_i(C)` for
the endomorphism `H_i(T)`. The corresponding linear equivalence is
`CategoryTheory.Retract.homologyEquivRange` applied to `homologyMap_ordinaryProjection`. -/
theorem range_homologyMap_eq_range_ordinaryProjection {T : C ⟶ C} (h : Retract D C)
    (he : h.r ≫ h.i = ordinaryProjection T) (i : ι) :
    LinearMap.range (homologyMap h.i i).hom =
      LinearMap.range (Module.End.ordinaryProjection (homologyMap T i).hom) :=
  h.range_homologyMap_i_eq_range i he (homologyMap_ordinaryProjection T i)

/-- If `D` is a retract of `C` cut out by `𝟙 - e_T`, so that `D` is the non-ordinary summand
`C_nord`, then the inclusion maps `H_i(D)` onto the non-ordinary part of `H_i(C)` for the
endomorphism `H_i(T)`. The corresponding linear equivalence is
`CategoryTheory.Retract.homologyEquivKer` applied to `homologyMap_ordinaryProjection`. -/
theorem range_homologyMap_eq_ker_ordinaryProjection {T : C ⟶ C} (h : Retract D C)
    (he : h.r ≫ h.i = 𝟙 C - ordinaryProjection T) (i : ι) :
    LinearMap.range (homologyMap h.i i).hom =
      LinearMap.ker (Module.End.ordinaryProjection (homologyMap T i).hom) :=
  h.range_homologyMap_i_eq_ker i he (homologyMap_ordinaryProjection T i)
    Module.End.isIdempotentElem_ordinaryProjection

/-! ### The ordinary and non-ordinary summands -/

open Limits

/-- The ordinary summand `C_ord` of a complex of finite modules for the chain endomorphism `T`:
the kernel of `𝟙 - e_T`, the subcomplex on which the ordinary projector acts as the identity. -/
noncomputable abbrev ordinaryPart (T : C ⟶ C) : HomologicalComplex (ModuleCat R) c :=
  kernel (𝟙 C - ordinaryProjection T)

/-- The non-ordinary summand `C_nord` of a complex of finite modules for the chain endomorphism
`T`: the kernel of the ordinary projector `e_T`. -/
noncomputable abbrev nonOrdinaryPart (T : C ⟶ C) : HomologicalComplex (ModuleCat R) c :=
  kernel (ordinaryProjection T)

/-- The ordinary summand is a retract of `C` cut out by `e_T`: the inclusion is the kernel
inclusion and the retraction is the corestriction of the ordinary projector. -/
noncomputable def ordinaryRetract (T : C ⟶ C) : Retract (ordinaryPart T) C :=
  TauCeti.kernelIdSubRetract (ordinaryProjection_comp_ordinaryProjection T)

/-- The non-ordinary summand is a retract of `C` cut out by `𝟙 - e_T`: the inclusion is the kernel
inclusion and the retraction is the corestriction of `𝟙 - e_T`. -/
noncomputable def nonOrdinaryRetract (T : C ⟶ C) : Retract (nonOrdinaryPart T) C :=
  TauCeti.kernelRetract (ordinaryProjection_comp_ordinaryProjection T)

/-- The inclusion of the ordinary summand is the kernel inclusion of `𝟙 - e_T`. -/
@[simp]
theorem ordinaryRetract_i (T : C ⟶ C) :
    (ordinaryRetract T).i = kernel.ι (𝟙 C - ordinaryProjection T) :=
  TauCeti.kernelIdSubRetract_i _

/-- The inclusion of the non-ordinary summand is the kernel inclusion of `e_T`. -/
@[simp]
theorem nonOrdinaryRetract_i (T : C ⟶ C) :
    (nonOrdinaryRetract T).i = kernel.ι (ordinaryProjection T) :=
  TauCeti.kernelRetract_i _

/-- The retraction onto the ordinary summand, followed by the kernel inclusion, is the ordinary
projector. -/
@[reassoc (attr := simp)]
theorem ordinaryRetract_r_ι (T : C ⟶ C) :
    (ordinaryRetract T).r ≫ kernel.ι (𝟙 C - ordinaryProjection T) = ordinaryProjection T :=
  TauCeti.kernelIdSubRetract_r_ι _

/-- The retraction onto the non-ordinary summand, followed by the kernel inclusion, is
`𝟙 - e_T`. -/
@[reassoc (attr := simp)]
theorem nonOrdinaryRetract_r_ι (T : C ⟶ C) :
    (nonOrdinaryRetract T).r ≫ kernel.ι (ordinaryProjection T) =
      𝟙 C - ordinaryProjection T :=
  TauCeti.kernelRetract_r_ι _

/-- A complex of finite modules is the biproduct of its ordinary and non-ordinary summands,
because `e_T + (𝟙 - e_T) = 𝟙`. -/
noncomputable def isoBiprodOrdinaryPart (T : C ⟶ C) : C ≅ ordinaryPart T ⊞ nonOrdinaryPart T :=
  TauCeti.isoBiprodKernelOfIdempotent (ordinaryProjection_comp_ordinaryProjection T)

/-- The first component of `isoBiprodOrdinaryPart` is the retraction onto the ordinary
summand. -/
@[reassoc (attr := simp)]
theorem isoBiprodOrdinaryPart_hom_fst (T : C ⟶ C) :
    (isoBiprodOrdinaryPart T).hom ≫ biprod.fst = (ordinaryRetract T).r :=
  TauCeti.isoBiprodKernelOfIdempotent_hom_fst _

/-- The second component of `isoBiprodOrdinaryPart` is the retraction onto the non-ordinary
summand. -/
@[reassoc (attr := simp)]
theorem isoBiprodOrdinaryPart_hom_snd (T : C ⟶ C) :
    (isoBiprodOrdinaryPart T).hom ≫ biprod.snd = (nonOrdinaryRetract T).r :=
  TauCeti.isoBiprodKernelOfIdempotent_hom_snd _

/-- Under `isoBiprodOrdinaryPart`, the first biproduct inclusion is the inclusion of the ordinary
summand. -/
@[reassoc (attr := simp)]
theorem isoBiprodOrdinaryPart_inl_inv (T : C ⟶ C) :
    biprod.inl ≫ (isoBiprodOrdinaryPart T).inv = kernel.ι (𝟙 C - ordinaryProjection T) :=
  TauCeti.isoBiprodKernelOfIdempotent_inl_inv _

/-- Under `isoBiprodOrdinaryPart`, the second biproduct inclusion is the inclusion of the
non-ordinary summand. -/
@[reassoc (attr := simp)]
theorem isoBiprodOrdinaryPart_inr_inv (T : C ⟶ C) :
    biprod.inr ≫ (isoBiprodOrdinaryPart T).inv = kernel.ι (ordinaryProjection T) :=
  TauCeti.isoBiprodKernelOfIdempotent_inr_inv _

/-- The homology of the ordinary summand `C_ord` is the ordinary part of the homology of `C` for
the endomorphism `H_i(T)`, through the map induced by the inclusion. -/
noncomputable def homologyOrdinaryPartEquiv (T : C ⟶ C) (i : ι) :
    (ordinaryPart T).homology i ≃ₗ[R]
      LinearMap.range (Module.End.ordinaryProjection (homologyMap T i).hom) :=
  (ordinaryRetract T).homologyEquivRange i (by rw [ordinaryRetract_i, ordinaryRetract_r_ι])
    (homologyMap_ordinaryProjection T i)

/-- The identification `homologyOrdinaryPartEquiv` is the map induced on homology by the
inclusion of the ordinary summand. -/
@[simp]
theorem coe_homologyOrdinaryPartEquiv_apply (T : C ⟶ C) (i : ι)
    (x : (ordinaryPart T).homology i) :
    (homologyOrdinaryPartEquiv T i x : C.homology i) = homologyMap (ordinaryRetract T).i i x :=
  Retract.coe_homologyEquivRange_apply _ _ _ _ _

/-- The homology of the non-ordinary summand `C_nord` is the non-ordinary part of the homology of
`C` for the endomorphism `H_i(T)`, through the map induced by the inclusion. -/
noncomputable def homologyNonOrdinaryPartEquiv (T : C ⟶ C) (i : ι) :
    (nonOrdinaryPart T).homology i ≃ₗ[R]
      LinearMap.ker (Module.End.ordinaryProjection (homologyMap T i).hom) :=
  (nonOrdinaryRetract T).homologyEquivKer i
    (by rw [nonOrdinaryRetract_i, nonOrdinaryRetract_r_ι])
    (homologyMap_ordinaryProjection T i) Module.End.isIdempotentElem_ordinaryProjection

/-- The identification `homologyNonOrdinaryPartEquiv` is the map induced on homology by the
inclusion of the non-ordinary summand. -/
@[simp]
theorem coe_homologyNonOrdinaryPartEquiv_apply (T : C ⟶ C) (i : ι)
    (x : (nonOrdinaryPart T).homology i) :
    (homologyNonOrdinaryPartEquiv T i x : C.homology i) =
      homologyMap (nonOrdinaryRetract T).i i x :=
  Retract.coe_homologyEquivKer_apply _ _ _ _ _ _

end HomologicalComplex
