/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.OrdinaryProjection
public import TauCeti.LinearAlgebra.End.LocallyFiniteOrdinaryProjection
import TauCeti.Algebra.Homology.ModuleCat.ArtinRees

/-!
# Ordinary parts of complexes over adically complete rings

Let `I` be an ideal of a commutative ring `R` with finite quotients `R ⧸ I ^ n`, and let `C` be a
homological complex of `I`-adically complete `R`-modules. A chain endomorphism `T : C ⟶ C` is
*locally finite* (`HomologicalComplex.Hom.IsLocallyFinite`) when each component `T.f i` is
locally finite for `I` (`Module.End.IsLocallyFinite`); this holds for every `T` when the terms are
finite modules. The degreewise ordinary projectors `e_{T_i} = lim_m T_i ^ m !`
(`Module.End.IsLocallyFinite.ordinaryProjection`) then form a chain map
`HomologicalComplex.Hom.IsLocallyFinite.ordinaryProjection`, because the differentials intertwine
the components of `T`. It is an idempotent commuting with `T`, natural in equivariant chain maps,
and it splits `C` as the biproduct of its ordinary and non-ordinary summands
(`HomologicalComplex.Hom.IsLocallyFinite.isoBiprodOrdinaryPart`). When the terms are finite as
sets it is the projector `HomologicalComplex.ordinaryProjection` of complexes of finite modules.

Over a noetherian ring, if the degree-`i` term is a finite module, `H_i(C)` is `I`-adically
complete and `H_i(T)` is locally finite for `I` (the last two are needed to form the ordinary
projector of `H_i(T)`), then the projector computes the ordinary part of homology: it induces on
`H_i(C)` the ordinary projector of the endomorphism `H_i(T)`
(`HomologicalComplex.Hom.IsLocallyFinite.homologyMap_ordinaryProjection`). Hence, under the same
hypotheses, `H_i(C_ord)` is the ordinary part and `H_i(C_nord)` the non-ordinary part of `H_i(C)`.
When `R` itself is `I`-adically complete and noetherian, the two extra hypotheses hold for finite
`C_i`, by `IsAdicComplete.of_finite` and `Module.End.isLocallyFinite_of_finite`; this file does
not derive them when only the terms are complete. Unlike the
case of terms that are finite as sets, no power of `T` need agree with `e_T`, even in a single
degree. Instead, `T ^ m ! - e_T` maps the cycles of degree `i` into arbitrarily high powers of `I`
times `C_i`. The Artin–Rees lemma turns this into high powers of `I` times the cycles, and hence
times `H_i(C)` (`HomologicalComplex.exists_homologyπ_mem_pow_smul_top`).

The summands, their retracts, the decomposition and the homology equivalences are the general
constructions for an idempotent chain map (`TauCeti.kernelIdSubRetract`, `TauCeti.kernelRetract`,
`TauCeti.isoBiprodKernelOfIdempotent`, `CategoryTheory.Retract.homologyEquivRange`,
`CategoryTheory.Retract.homologyEquivKer`) applied to `e_T`.

This is the adic form of Khare and Thorne's degreewise ordinary parts of complexes, for complexes
of finite modules over a complete noetherian local ring with finite residue field. It also gives
the chain idempotent of a locally finite endomorphism of a complex of complete modules that need
not be finitely generated, used by Pilloni for complete flat complexes.

## Main definitions

* `HomologicalComplex.Hom.IsLocallyFinite`: every component of a chain endomorphism is locally
  finite for `I`.
* `HomologicalComplex.Hom.IsLocallyFinite.ordinaryProjection`: the degreewise ordinary projector
  `e_T` of a locally finite chain endomorphism of a complex of complete modules.
* `HomologicalComplex.Hom.IsLocallyFinite.ordinaryPart` and
  `HomologicalComplex.Hom.IsLocallyFinite.nonOrdinaryPart`: the summands `C_ord = ker (𝟙 - e_T)`
  and `C_nord = ker e_T`.
* `HomologicalComplex.Hom.IsLocallyFinite.isoBiprodOrdinaryPart`: `C ≅ C_ord ⊞ C_nord`.
* `HomologicalComplex.Hom.IsLocallyFinite.homologyOrdinaryPartEquiv` and
  `HomologicalComplex.Hom.IsLocallyFinite.homologyNonOrdinaryPartEquiv`: `H_i(C_ord) ≅ H_i(C)_ord`
  and `H_i(C_nord) ≅ H_i(C)_nord`.

## Main results

* `HomologicalComplex.isLocallyFinite_homologyMap`: over a noetherian ring, the homology of a chain
  endomorphism is locally finite for `I` in each degree where the endomorphism is and the term is
  killed by a power of `I`.
* `HomologicalComplex.isLocallyFinite_f_iff_isLocallyFinite_homologyMap`: in a degree where the
  differentials vanish, a chain endomorphism is locally finite exactly when its homology is.
* `HomotopyEquiv.isLocallyFinite_homologyMap_iff`: chain endomorphisms which correspond under a
  homotopy equivalence have locally finite homology in the same degrees.
* `HomologicalComplex.Hom.IsLocallyFinite.ordinaryProjection_comp_ordinaryProjection`: `e_T` is
  idempotent.
* `HomologicalComplex.Hom.IsLocallyFinite.ordinaryProjection_comp_eq_comp_ordinaryProjection`:
  naturality of `e_T` for chain maps intertwining the endomorphisms.
* `HomologicalComplex.Hom.IsLocallyFinite.ordinaryProjection_eq_ordinaryProjection`: for terms
  that are finite as sets, `e_T` is the projector of complexes of finite modules.
* `HomologicalComplex.Hom.IsLocallyFinite.homologyMap_ordinaryProjection`: `H_i(e_T)` is the
  ordinary projector of `H_i(T)`, for finite `C_i` over a noetherian ring with `H_i(C)` complete
  and `H_i(T)` locally finite.
* `HomologicalComplex.Hom.IsLocallyFinite.range_homologyMap_eq_range_ordinaryProjection` and
  `HomologicalComplex.Hom.IsLocallyFinite.range_homologyMap_eq_ker_ordinaryProjection`: for any
  splitting of `e_T` or `𝟙 - e_T`, the summand has the ordinary or non-ordinary part of `H_i(C)`
  as homology.

## References

* C. Khare and J. Thorne, *Potential automorphy and the Leopoldt conjecture*, Amer. J. Math. 139
  (2017), §2.4, Lemmas 2.10 and 2.11.
* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*,
  Duke Math. J. 169 (2020), §2.3.
-/

public section

open CategoryTheory Filter Limits
open scoped Nat

universe v

namespace HomologicalComplex

variable {R : Type*} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  {C D : HomologicalComplex (ModuleCat.{v} R) c} {I : Ideal R}

/-! ### Local finiteness on homology -/

/-- **Homology of a locally finite endomorphism.** Over a noetherian ring, let `T` be a chain
endomorphism of a complex `C` whose degree-`i` term is killed by a power of `I`. If `T` is locally
finite for `I` in degree `i`, then so is the endomorphism it induces on `Hᵢ(C)`. -/
theorem isLocallyFinite_homologyMap [IsNoetherianRing R] {T : C ⟶ C} {i : ι}
    (hT : Module.End.IsLocallyFinite (T.f i).hom I) {m : ℕ}
    (hm : I ^ m • (⊤ : Submodule R (C.X i)) = ⊥) :
    Module.End.IsLocallyFinite (homologyMap T i).hom I := by
  -- The cycles are a submodule of `Cᵢ` and the homology a quotient of the cycles.
  have hcycles : Module.End.IsLocallyFinite (cyclesMap T i).hom I :=
    hT.of_injective ((ModuleCat.mono_iff_injective (C.iCycles i)).1 inferInstance)
      (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, cyclesMap_i]) hm
  exact hcycles.of_surjective ((ModuleCat.epi_iff_surjective (C.homologyπ i)).1 inferInstance)
    (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, homologyπ_naturality])

/-- In a degree `j` where all differentials into and out of `j` vanish, a chain endomorphism is
locally finite exactly when the endomorphism it induces on `Hⱼ(C)` is. -/
theorem isLocallyFinite_f_iff_isLocallyFinite_homologyMap (T : C ⟶ C) {j : ι}
    (hin : ∀ i, C.d i j = 0) (hout : ∀ k, C.d j k = 0) :
    Module.End.IsLocallyFinite (T.f j).hom I ↔
      Module.End.IsLocallyFinite (homologyMap T j).hom I := by
  have := C.isIso_iCycles j (c.next j) rfl (hout _)
  have := C.isIso_homologyπ (c.prev j) j rfl (hin _)
  rw [← Module.End.isLocallyFinite_iff_of_bijective
      (ConcreteCategory.bijective_of_isIso (C.iCycles j))
      (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, cyclesMap_i]),
    Module.End.isLocallyFinite_iff_of_bijective
      (ConcreteCategory.bijective_of_isIso (C.homologyπ j))
      (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, homologyπ_naturality])]

namespace Hom

/-- A chain endomorphism `T` of a complex of modules is *locally finite* for the ideal `I` when
each of its components is (`Module.End.IsLocallyFinite`): modulo every `I ^ n • C_i`, the orbit
of each vector of `C_i` lies in a finitely generated submodule. -/
def IsLocallyFinite (T : C ⟶ C) (I : Ideal R) : Prop :=
  ∀ i, Module.End.IsLocallyFinite (T.f i).hom I

/-- Unfolding lemma for `HomologicalComplex.Hom.IsLocallyFinite`. -/
theorem isLocallyFinite_iff {T : C ⟶ C} :
    T.IsLocallyFinite I ↔ ∀ i, Module.End.IsLocallyFinite (T.f i).hom I :=
  Iff.rfl

/-- Every chain endomorphism of a complex of finite modules is locally finite. -/
@[simp]
theorem isLocallyFinite_of_finite [∀ i, Module.Finite R (C.X i)] {T : C ⟶ C} :
    T.IsLocallyFinite I :=
  fun _ ↦ Module.End.isLocallyFinite_of_finite

/-- The identity chain endomorphism is locally finite. -/
@[simp]
theorem isLocallyFinite_id : Hom.IsLocallyFinite (𝟙 C) I := fun _ ↦ by
  rw [id_f, ModuleCat.hom_id, ← Module.End.one_eq_id]
  exact Module.End.isLocallyFinite_one

/-- The zero chain endomorphism is locally finite. -/
@[simp]
theorem isLocallyFinite_zero : Hom.IsLocallyFinite (0 : C ⟶ C) I := fun _ ↦ by
  rw [zero_f, ModuleCat.hom_zero]
  exact Module.End.isLocallyFinite_zero

namespace IsLocallyFinite

/-- The components of a locally finite chain endomorphism are locally finite. -/
theorem isLocallyFinite_f {T : C ⟶ C} (hT : T.IsLocallyFinite I) (i : ι) :
    Module.End.IsLocallyFinite (T.f i).hom I :=
  hT i

variable [∀ n, Finite (R ⧸ I ^ n)] [∀ i, IsAdicComplete I (C.X i)] {T : C ⟶ C}
  (hT : T.IsLocallyFinite I)

/-- The degreewise ordinary projector `e_T` of a locally finite chain endomorphism `T` of a
complex of `I`-adically complete modules: in degree `i` it is the ordinary projector
`lim_m T_i ^ m !` of the component `T_i`, the projection of `C_i` onto the part where `T` is
invertible along the part where `T` is topologically nilpotent. -/
noncomputable def ordinaryProjection : C ⟶ C where
  f i := ModuleCat.ofHom (hT.isLocallyFinite_f i).ordinaryProjection
  comm' i j _ := ModuleCat.hom_ext <| by
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    exact (Module.End.IsLocallyFinite.ordinaryProjection_comp_eq_comp_ordinaryProjection _ _
      (congrArg ModuleCat.Hom.hom (T.comm i j)).symm).symm

/-- In degree `i`, the ordinary projector of `T` is the ordinary projector of `T.f i`. -/
@[simp]
theorem ordinaryProjection_f (i : ι) :
    (hT.ordinaryProjection.f i).hom = (hT.isLocallyFinite_f i).ordinaryProjection :=
  (rfl)

/-- The ordinary projector is idempotent. -/
@[reassoc (attr := simp)]
theorem ordinaryProjection_comp_ordinaryProjection :
    hT.ordinaryProjection ≫ hT.ordinaryProjection = hT.ordinaryProjection := by
  ext i : 2
  simp only [comp_f, ModuleCat.hom_comp, ordinaryProjection_f]
  exact (hT.isLocallyFinite_f i).isIdempotentElem_ordinaryProjection.eq

/-- Naturality of the ordinary projector: a chain map intertwining locally finite chain
endomorphisms of two complexes of complete modules intertwines their ordinary projectors. -/
@[reassoc]
theorem ordinaryProjection_comp_eq_comp_ordinaryProjection [∀ i, IsAdicComplete I (D.X i)]
    {T' : D ⟶ D} (hT' : T'.IsLocallyFinite I) {f : C ⟶ D} (h : T ≫ f = f ≫ T') :
    hT.ordinaryProjection ≫ f = f ≫ hT'.ordinaryProjection := by
  ext i : 2
  simp only [comp_f, ModuleCat.hom_comp, ordinaryProjection_f]
  exact (Module.End.IsLocallyFinite.ordinaryProjection_comp_eq_comp_ordinaryProjection _ _
    (congrArg ModuleCat.Hom.hom (congrArg (fun g ↦ g.f i) h)).symm).symm

/-- The ordinary projector of a locally finite chain endomorphism commutes with it. -/
@[reassoc]
theorem ordinaryProjection_comm : hT.ordinaryProjection ≫ T = T ≫ hT.ordinaryProjection :=
  hT.ordinaryProjection_comp_eq_comp_ordinaryProjection hT rfl

/-- The ordinary projector of the identity is the identity. -/
@[simp]
theorem ordinaryProjection_id (h : Hom.IsLocallyFinite (𝟙 C) I) : h.ordinaryProjection = 𝟙 C := by
  ext i : 2
  simp only [ordinaryProjection_f, id_f, ModuleCat.hom_id]
  exact ((h.isLocallyFinite_f i).ordinaryProjection_eq_one_iff.2 isUnit_one).trans
    Module.End.one_eq_id

/-- The ordinary projector of the zero endomorphism is zero. -/
@[simp]
theorem ordinaryProjection_zero (h : Hom.IsLocallyFinite (0 : C ⟶ C) I) :
    h.ordinaryProjection = 0 := by
  ext i : 2
  simp only [ordinaryProjection_f, zero_f, ModuleCat.hom_zero]
  exact (h.isLocallyFinite_f i).ordinaryProjection_eq_zero_iff.2 fun _ _ ↦ ⟨1, by simp⟩

/-- When the terms are finite as sets, the ordinary projector of a locally finite chain
endomorphism is the degreewise ordinary projector `HomologicalComplex.ordinaryProjection` of a
complex of finite modules. -/
theorem ordinaryProjection_eq_ordinaryProjection [∀ i, Finite (C.X i)] :
    hT.ordinaryProjection = HomologicalComplex.ordinaryProjection T := by
  ext i : 2
  simp only [ordinaryProjection_f, HomologicalComplex.ordinaryProjection_f]
  rw [(hT.isLocallyFinite_f i).ordinaryProjection_eq_ordinaryProjection_ofIsAdicComplete
    fun _ ↦ Finite.of_surjective _ (Submodule.Quotient.mk_surjective _),
    Module.End.FiniteQuotientSystem.ordinaryProjection_eq_of_finite]

/-! ### The ordinary part of homology -/

/-- Over a noetherian ring, if the degree-`i` term is a finite module, `H_i(C)` is `I`-adically
complete and `H_i(T)` is locally finite for `I` (needed to form the ordinary projector of
`H_i(T)`), the map induced on `H_i` by the ordinary projector of `T` is the ordinary projector of
the map induced by `T`. -/
@[simp]
theorem homologyMap_ordinaryProjection [IsNoetherianRing R] (i : ι) [Module.Finite R (C.X i)]
    [IsAdicComplete I (C.homology i)] (hH : Module.End.IsLocallyFinite (homologyMap T i).hom I) :
    (homologyMap hT.ordinaryProjection i).hom = hH.ordinaryProjection := by
  obtain ⟨k, hk⟩ := exists_homologyπ_mem_pow_smul_top I C i
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := C.moduleCat_homologyπ_surjective i x
  refine (hH.ordinaryProjection_apply_eq_of_eventually_sub_mem fun n ↦ ?_).symm
  filter_upwards [(hT.isLocallyFinite_f i).eventually_pow_factorial_apply_sub_ordinaryProjection_mem
    (C.iCycles i z) (n + k)] with m hm
  -- `H_i(T) ^ m ! - H_i(e_T)` is induced by the chain map `ψ = T ^ m ! - e_T`
  let ψ := (End.of T ^ m !).asHom - hT.ordinaryProjection
  have hπ : (homologyMap ψ i).hom (C.homologyπ i z) = C.homologyπ i (cyclesMap ψ i z) :=
    moduleCat_homologyMap_homologyπ ψ i z
  have hι : C.iCycles i (cyclesMap ψ i z) = (ψ.f i).hom (C.iCycles i z) :=
    C.moduleCat_iCycles_cyclesMap_apply i ψ z
  rw [← moduleCat_homologyMap_pow, ← LinearMap.sub_apply, ← ModuleCat.hom_sub, ← homologyMap_sub,
    hπ]
  refine hk n _ ?_
  rwa [hι, sub_f_apply, ModuleCat.hom_sub, LinearMap.sub_apply, moduleCat_pow_f,
    ordinaryProjection_f]

variable {hT}

/-- If `D` is a retract of `C` cut out by the ordinary projector of `T`, so that `D` is the
ordinary summand `C_ord`, then the inclusion maps `H_i(D)` onto the ordinary part of `H_i(C)` for
the endomorphism `H_i(T)`, provided `C_i` is finite over a noetherian ring, `H_i(C)` is
`I`-adically complete and `H_i(T)` is locally finite for `I`. The corresponding linear
equivalence is `CategoryTheory.Retract.homologyEquivRange` applied to
`homologyMap_ordinaryProjection`. -/
theorem range_homologyMap_eq_range_ordinaryProjection [IsNoetherianRing R] (h : Retract D C)
    (he : h.r ≫ h.i = hT.ordinaryProjection) (i : ι) [Module.Finite R (C.X i)]
    [IsAdicComplete I (C.homology i)] (hH : Module.End.IsLocallyFinite (homologyMap T i).hom I) :
    LinearMap.range (homologyMap h.i i).hom = LinearMap.range hH.ordinaryProjection :=
  h.range_homologyMap_i_eq_range i he (homologyMap_ordinaryProjection hT i hH)

/-- If `D` is a retract of `C` cut out by `𝟙 - e_T`, so that `D` is the non-ordinary summand
`C_nord`, then the inclusion maps `H_i(D)` onto the non-ordinary part of `H_i(C)` for the
endomorphism `H_i(T)`, provided `C_i` is finite over a noetherian ring, `H_i(C)` is `I`-adically
complete and `H_i(T)` is locally finite for `I`. The corresponding linear equivalence is
`CategoryTheory.Retract.homologyEquivKer` applied to `homologyMap_ordinaryProjection`. -/
theorem range_homologyMap_eq_ker_ordinaryProjection [IsNoetherianRing R] (h : Retract D C)
    (he : h.r ≫ h.i = 𝟙 C - hT.ordinaryProjection) (i : ι) [Module.Finite R (C.X i)]
    [IsAdicComplete I (C.homology i)] (hH : Module.End.IsLocallyFinite (homologyMap T i).hom I) :
    LinearMap.range (homologyMap h.i i).hom = LinearMap.ker hH.ordinaryProjection :=
  h.range_homologyMap_i_eq_ker i he (homologyMap_ordinaryProjection hT i hH)
    hH.isIdempotentElem_ordinaryProjection

/-! ### The ordinary and non-ordinary summands -/

variable (hT)

/-- The ordinary summand `C_ord` of a complex of complete modules for the locally finite chain
endomorphism `T`: the kernel of `𝟙 - e_T`, the subcomplex on which the ordinary projector acts as
the identity. -/
noncomputable abbrev ordinaryPart : HomologicalComplex (ModuleCat.{v} R) c :=
  kernel (𝟙 C - hT.ordinaryProjection)

/-- The non-ordinary summand `C_nord` of a complex of complete modules for the locally finite
chain endomorphism `T`: the kernel of the ordinary projector `e_T`. -/
noncomputable abbrev nonOrdinaryPart : HomologicalComplex (ModuleCat.{v} R) c :=
  kernel hT.ordinaryProjection

/-- The ordinary summand is a retract of `C` cut out by `e_T`: the inclusion is the kernel
inclusion and the retraction is the corestriction of the ordinary projector. -/
noncomputable def ordinaryRetract : Retract hT.ordinaryPart C :=
  TauCeti.kernelIdSubRetract hT.ordinaryProjection_comp_ordinaryProjection

/-- The non-ordinary summand is a retract of `C` cut out by `𝟙 - e_T`: the inclusion is the kernel
inclusion and the retraction is the corestriction of `𝟙 - e_T`. -/
noncomputable def nonOrdinaryRetract : Retract hT.nonOrdinaryPart C :=
  TauCeti.kernelRetract hT.ordinaryProjection_comp_ordinaryProjection

/-- The inclusion of the ordinary summand is the kernel inclusion of `𝟙 - e_T`. -/
@[simp]
theorem ordinaryRetract_i : hT.ordinaryRetract.i = kernel.ι (𝟙 C - hT.ordinaryProjection) :=
  TauCeti.kernelIdSubRetract_i _

/-- The inclusion of the non-ordinary summand is the kernel inclusion of `e_T`. -/
@[simp]
theorem nonOrdinaryRetract_i : hT.nonOrdinaryRetract.i = kernel.ι hT.ordinaryProjection :=
  TauCeti.kernelRetract_i _

/-- The retraction onto the ordinary summand, followed by the kernel inclusion, is the ordinary
projector. -/
@[reassoc (attr := simp)]
theorem ordinaryRetract_r_ι :
    hT.ordinaryRetract.r ≫ kernel.ι (𝟙 C - hT.ordinaryProjection) = hT.ordinaryProjection :=
  TauCeti.kernelIdSubRetract_r_ι _

/-- The retraction onto the non-ordinary summand, followed by the kernel inclusion, is
`𝟙 - e_T`. -/
@[reassoc (attr := simp)]
theorem nonOrdinaryRetract_r_ι :
    hT.nonOrdinaryRetract.r ≫ kernel.ι hT.ordinaryProjection = 𝟙 C - hT.ordinaryProjection :=
  TauCeti.kernelRetract_r_ι _

/-- A complex of complete modules is the biproduct of its ordinary and non-ordinary summands for a
locally finite chain endomorphism, because `e_T + (𝟙 - e_T) = 𝟙`. -/
noncomputable def isoBiprodOrdinaryPart : C ≅ hT.ordinaryPart ⊞ hT.nonOrdinaryPart :=
  TauCeti.isoBiprodKernelOfIdempotent hT.ordinaryProjection_comp_ordinaryProjection

/-- The first component of `isoBiprodOrdinaryPart` is the retraction onto the ordinary
summand. -/
@[reassoc (attr := simp)]
theorem isoBiprodOrdinaryPart_hom_fst :
    hT.isoBiprodOrdinaryPart.hom ≫ biprod.fst = hT.ordinaryRetract.r :=
  TauCeti.isoBiprodKernelOfIdempotent_hom_fst _

/-- The second component of `isoBiprodOrdinaryPart` is the retraction onto the non-ordinary
summand. -/
@[reassoc (attr := simp)]
theorem isoBiprodOrdinaryPart_hom_snd :
    hT.isoBiprodOrdinaryPart.hom ≫ biprod.snd = hT.nonOrdinaryRetract.r :=
  TauCeti.isoBiprodKernelOfIdempotent_hom_snd _

/-- Under `isoBiprodOrdinaryPart`, the first biproduct inclusion is the inclusion of the ordinary
summand. -/
@[reassoc (attr := simp)]
theorem isoBiprodOrdinaryPart_inl_inv :
    biprod.inl ≫ hT.isoBiprodOrdinaryPart.inv = kernel.ι (𝟙 C - hT.ordinaryProjection) :=
  TauCeti.isoBiprodKernelOfIdempotent_inl_inv _

/-- Under `isoBiprodOrdinaryPart`, the second biproduct inclusion is the inclusion of the
non-ordinary summand. -/
@[reassoc (attr := simp)]
theorem isoBiprodOrdinaryPart_inr_inv :
    biprod.inr ≫ hT.isoBiprodOrdinaryPart.inv = kernel.ι hT.ordinaryProjection :=
  TauCeti.isoBiprodKernelOfIdempotent_inr_inv _

/-- Over a noetherian ring, if the degree-`i` term is a finite module, `H_i(C)` is `I`-adically
complete and `H_i(T)` is locally finite for `I`, the homology of the ordinary summand `C_ord` is
the ordinary part of the homology of `C` for the endomorphism `H_i(T)`, through the map induced by
the inclusion. -/
noncomputable def homologyOrdinaryPartEquiv [IsNoetherianRing R] (i : ι)
    [Module.Finite R (C.X i)] [IsAdicComplete I (C.homology i)]
    (hH : Module.End.IsLocallyFinite (homologyMap T i).hom I) :
    hT.ordinaryPart.homology i ≃ₗ[R] LinearMap.range hH.ordinaryProjection :=
  hT.ordinaryRetract.homologyEquivRange i (by rw [ordinaryRetract_i, ordinaryRetract_r_ι])
    (homologyMap_ordinaryProjection hT i hH)

/-- The identification `homologyOrdinaryPartEquiv` is the map induced on homology by the
inclusion of the ordinary summand. -/
@[simp]
theorem coe_homologyOrdinaryPartEquiv_apply [IsNoetherianRing R] (i : ι)
    [Module.Finite R (C.X i)] [IsAdicComplete I (C.homology i)]
    (hH : Module.End.IsLocallyFinite (homologyMap T i).hom I) (x : hT.ordinaryPart.homology i) :
    (hT.homologyOrdinaryPartEquiv i hH x : C.homology i) = homologyMap hT.ordinaryRetract.i i x :=
  Retract.coe_homologyEquivRange_apply _ _ _ _ _

/-- Over a noetherian ring, if the degree-`i` term is a finite module, `H_i(C)` is `I`-adically
complete and `H_i(T)` is locally finite for `I`, the homology of the non-ordinary summand `C_nord`
is the non-ordinary part of the homology of `C` for the endomorphism `H_i(T)`, through the map
induced by the inclusion. -/
noncomputable def homologyNonOrdinaryPartEquiv [IsNoetherianRing R] (i : ι)
    [Module.Finite R (C.X i)] [IsAdicComplete I (C.homology i)]
    (hH : Module.End.IsLocallyFinite (homologyMap T i).hom I) :
    hT.nonOrdinaryPart.homology i ≃ₗ[R] LinearMap.ker hH.ordinaryProjection :=
  hT.nonOrdinaryRetract.homologyEquivKer i (by rw [nonOrdinaryRetract_i, nonOrdinaryRetract_r_ι])
    (homologyMap_ordinaryProjection hT i hH) hH.isIdempotentElem_ordinaryProjection

/-- The identification `homologyNonOrdinaryPartEquiv` is the map induced on homology by the
inclusion of the non-ordinary summand. -/
@[simp]
theorem coe_homologyNonOrdinaryPartEquiv_apply [IsNoetherianRing R] (i : ι)
    [Module.Finite R (C.X i)] [IsAdicComplete I (C.homology i)]
    (hH : Module.End.IsLocallyFinite (homologyMap T i).hom I)
    (x : hT.nonOrdinaryPart.homology i) :
    (hT.homologyNonOrdinaryPartEquiv i hH x : C.homology i) =
      homologyMap hT.nonOrdinaryRetract.i i x :=
  Retract.coe_homologyEquivKer_apply _ _ _ _ _ _

end IsLocallyFinite

end Hom

end HomologicalComplex

namespace HomotopyEquiv

open HomologicalComplex

variable {R : Type*} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  {N C : HomologicalComplex (ModuleCat.{v} R) c} {I : Ideal R}

/-- **Local finiteness of homology is a homotopy invariant.** Let `e : N ≃ C` be a homotopy
equivalence and `T : C ⟶ C`, `T' : N ⟶ N` chain endomorphisms with `e ∘ T'` homotopic to
`T ∘ e`. Then `Hᵢ(T')` is locally finite exactly when `Hᵢ(T)` is. -/
theorem isLocallyFinite_homologyMap_iff (e : HomotopyEquiv N C) {T : C ⟶ C} {T' : N ⟶ N}
    (h : Homotopy (e.hom ≫ T) (T' ≫ e.hom)) (i : ι) :
    Module.End.IsLocallyFinite (homologyMap T' i).hom I ↔
      Module.End.IsLocallyFinite (homologyMap T i).hom I :=
  Module.End.isLocallyFinite_iff_of_bijective
    (ConcreteCategory.bijective_of_isIso (e.toHomologyIso i).hom) (by
      rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, toHomologyIso,
        ← homologyMap_comp, ← homologyMap_comp, h.homologyMap_eq])

end HomotopyEquiv
