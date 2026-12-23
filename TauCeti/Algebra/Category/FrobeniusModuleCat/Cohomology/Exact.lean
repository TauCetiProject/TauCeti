/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Extension
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.Algebra.Module.SnakeLemma

/-!
# The six-term exact sequence of difference cohomology

For a short exact sequence of difference modules over a ring with automorphism,
apply the snake lemma to Frobenius minus the identity over the fixed ring.
This gives the sequence of fixed vectors, followed by the sequence of coinvariants.

* `connecting_apply` computes the connecting map using any lift.
* `connecting_eq_splittingCocycle` identifies it with evaluation of a splitting
  cocycle whenever a linear splitting exists.
* `connecting_naturality` transports the obstruction along a morphism of sequences.
* `exists_fixed_lift_iff_of_splitting` gives the difference equation for lifting a
  fixed vector through an extension.
* `connecting_eq_zero_iff_of_fixed_basis` detects splitting when the quotient has a
  basis of fixed vectors.

The connecting map uses the convention `Φ - 1` throughout.
-/

public section

open CategoryTheory

namespace TauCeti.FrobeniusModuleCat

variable {R : Type*} [CommRing R] {σ : R ≃+* R}
  {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)

noncomputable section

section Maps

variable {τ : R →+* R} {M N : FrobeniusModuleCat τ}

/-- The map on fixed vectors induced by a Frobenius module morphism. -/
def kerMap (f : M ⟶ N) :
    LinearMap.ker M.frobeniusSubOne →ₗ[τ.eqLocus (RingHom.id R)] LinearMap.ker N.frobeniusSubOne :=
  (restrictScalarsHom f).hom.restrict (fun _ hx => ker_frobeniusSubOne_le_comap f hx)

/-- The map on coinvariants induced by a Frobenius module morphism. -/
def cokerMap (f : M ⟶ N) :
    (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) →ₗ[τ.eqLocus (RingHom.id R)]
      N.carrier ⧸ LinearMap.range N.frobeniusSubOne :=
  (LinearMap.range M.frobeniusSubOne).mapQ _ (restrictScalarsHom f).hom
    (range_frobeniusSubOne_le_comap f)

@[simp] theorem kerMap_apply (f : M ⟶ N) (x : LinearMap.ker M.frobeniusSubOne) :
    (kerMap f x).val = f.hom.f x.val := by rfl

@[simp] theorem cokerMap_mk (f : M ⟶ N) (x : M.carrier) :
    cokerMap f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f.hom.f x) := by rfl

end Maps

include hS in
private theorem forgetShort : (S.map (forget (σ : R →+* R))).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact hS.map _

include hS in
/-- The underlying sequence stays exact over the fixed ring. -/
theorem exact_restrictScalarsHom :
    Function.Exact (restrictScalarsHom S.f).hom (restrictScalarsHom S.g).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (forgetShort hS).exact

include hS in
private theorem inj : Function.Injective (restrictScalarsHom S.f).hom :=
  (ModuleCat.mono_iff_injective S.f.hom.f).mp (forgetShort hS).mono_f

include hS in
private theorem surj : Function.Surjective (restrictScalarsHom S.g).hom :=
  (ModuleCat.epi_iff_surjective S.g.hom.f).mp (forgetShort hS).epi_g

/-- The connecting map from fixed vectors of the quotient to coinvariants of the submodule. -/
def connecting :
    LinearMap.ker S.X₃.frobeniusSubOne →ₗ[(σ : R →+* R).eqLocus (RingHom.id R)]
      S.X₁.carrier ⧸ LinearMap.range S.X₁.frobeniusSubOne :=
  (exact_restrictScalarsHom hS).snakeδ (exact_restrictScalarsHom hS) (surj hS) (inj hS)
    (restrictScalarsHom_comp_frobeniusSubOne S.f) (restrictScalarsHom_comp_frobeniusSubOne S.g)

include hS in
/-- Exactness at the fixed vectors of the middle module. -/
theorem exact_kerMap : Function.Exact (kerMap S.f) (kerMap S.g) :=
  (exact_restrictScalarsHom hS).restrict_ker (inj hS)
    (restrictScalarsHom_comp_frobeniusSubOne S.f) (restrictScalarsHom_comp_frobeniusSubOne S.g)

/-- Exactness at the fixed vectors of the quotient. -/
theorem exact_kerMap_connecting : Function.Exact (kerMap S.g) (connecting hS) :=
  (exact_restrictScalarsHom hS).restrict_ker_snakeδ (exact_restrictScalarsHom hS)
    (surj hS) (inj hS) (restrictScalarsHom_comp_frobeniusSubOne S.f)
    (restrictScalarsHom_comp_frobeniusSubOne S.g)

/-- Exactness at the coinvariants of the submodule. -/
theorem exact_connecting_cokerMap : Function.Exact (connecting hS) (cokerMap S.f) :=
  (exact_restrictScalarsHom hS).snakeδ_mapQ_range (exact_restrictScalarsHom hS)
    (surj hS) (inj hS) (restrictScalarsHom_comp_frobeniusSubOne S.f)
    (restrictScalarsHom_comp_frobeniusSubOne S.g)

include hS in
/-- Exactness at the coinvariants of the middle module. -/
theorem exact_cokerMap : Function.Exact (cokerMap S.f) (cokerMap S.g) :=
  (exact_restrictScalarsHom hS).mapQ_range (surj hS)
    (restrictScalarsHom_comp_frobeniusSubOne S.f) (restrictScalarsHom_comp_frobeniusSubOne S.g)

/-- Lift a fixed vector and take the class of its Frobenius difference. -/
theorem connecting_apply (x : LinearMap.ker S.X₃.frobeniusSubOne) (y : S.X₂.carrier)
    (hy : S.g.hom.f y = x) (z : S.X₁.carrier) (hz : S.f.hom.f z = S.X₂.frobenius y - y) :
    connecting hS x = Submodule.Quotient.mk z :=
  (exact_restrictScalarsHom hS).snakeδ_apply (exact_restrictScalarsHom hS)
    (surj hS) (inj hS) (restrictScalarsHom_comp_frobeniusSubOne S.f)
    (restrictScalarsHom_comp_frobeniusSubOne S.g) x y hy z
      (hz.trans (frobeniusSubOne_apply _ _).symm)

/-- A splitting cocycle evaluated at a fixed vector represents its connecting class. -/
theorem connecting_eq_splittingCocycle (s : S.X₃.carrier →ₗ[R] S.X₂.carrier)
    (hs : S.g.hom.f.hom.comp s = LinearMap.id) (x : LinearMap.ker S.X₃.frobeniusSubOne) :
    connecting hS x = Submodule.Quotient.mk (splittingCocycle hS s hs x) := by
  refine connecting_apply hS x (s x) (LinearMap.congr_fun hs _) _ ?_
  have hx : S.X₃.frobeniusEquiv.symm x.val = x.val :=
    S.X₃.frobeniusEquiv.symm_apply_eq.mpr
      ((frobeniusEquiv_apply _ _).trans ((mem_ker_frobeniusSubOne _).mp x.prop)).symm
  rw [map_splittingCocycle, hx]

include hS in
/-- Fixed vectors of the submodule inject into fixed vectors of the middle module. -/
theorem injective_kerMap : Function.Injective (kerMap S.f) :=
  fun _ _ he => Subtype.ext (inj hS (congrArg Subtype.val he))

include hS in
/-- Coinvariants of the middle module surject onto coinvariants of the quotient. -/
theorem surjective_cokerMap : Function.Surjective (cokerMap S.g) := by
  intro x
  obtain ⟨y, rfl⟩ := (LinearMap.range S.X₃.frobeniusSubOne).mkQ_surjective x
  obtain ⟨z, rfl⟩ := surj hS y
  exact ⟨Submodule.Quotient.mk z, rfl⟩

/-- For the extension defined by a cocycle, evaluate that cocycle on fixed vectors. -/
@[simp] theorem connecting_cocycleExtension (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) (x : LinearMap.ker N.frobeniusSubOne) :
    connecting (cocycleExtensionShortComplex_shortExact M N c) x =
      Submodule.Quotient.mk (c x) := by
  have h := connecting_eq_splittingCocycle (cocycleExtensionShortComplex_shortExact M N c)
    (LinearMap.inr R M.carrier N.carrier) (cocycleExtensionShortComplex_g_comp_inr M N c) x
  rw [splittingCocycle_cocycleExtension] at h
  exact h

/-- The connecting map is natural in morphisms of short exact sequences. -/
theorem connecting_naturality {S' : ShortComplex (FrobeniusModuleCat (σ : R →+* R))}
    (hS' : S'.ShortExact) (φ : S ⟶ S') (x : LinearMap.ker S.X₃.frobeniusSubOne) :
    cokerMap φ.τ₁ (connecting hS x) = connecting hS' (kerMap φ.τ₃ x) := by
  obtain ⟨y, hy⟩ := surj hS x.val
  obtain ⟨z, hz⟩ := (exact_restrictScalarsHom hS (S.X₂.frobeniusSubOne y)).mp (by
    rw [← LinearMap.comp_apply, restrictScalarsHom_comp_frobeniusSubOne,
      LinearMap.comp_apply, hy]
    exact x.prop)
  rw [frobeniusSubOne_apply] at hz
  rw [connecting_apply hS x y hy z hz]
  symm
  refine connecting_apply hS' _ (φ.τ₂.hom.f y) ?_ (φ.τ₁.hom.f z) ?_
  · change S'.g.hom.f (φ.τ₂.hom.f y) = φ.τ₃.hom.f x.val
    rw [← hy]
    exact congrArg (fun f => f.hom.f y) φ.comm₂₃
  · have h : S'.f.hom.f (φ.τ₁.hom.f z) = φ.τ₂.hom.f (S.f.hom.f z) :=
      congrArg (fun f => f.hom.f z) φ.comm₁₂
    change S.f.hom.f z = S.X₂.frobenius y - y at hz
    rw [h, hz, map_sub, map_frobenius]

/-- The obstruction vanishes exactly when a fixed lift exists. -/
theorem connecting_eq_zero_iff (x : LinearMap.ker S.X₃.frobeniusSubOne) :
    connecting hS x = 0 ↔
      ∃ y : S.X₂.carrier, S.X₂.frobenius y = y ∧ S.g.hom.f y = x.val := by
  rw [exact_kerMap_connecting hS x]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (mem_ker_frobeniusSubOne _).mp y.prop, rfl⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨⟨y, (mem_ker_frobeniusSubOne _).mpr hy⟩, Subtype.ext hx⟩

/-- A fixed lift exists exactly when the splitting cocycle value is a Frobenius difference. -/
theorem exists_fixed_lift_iff_of_splitting (s : S.X₃.carrier →ₗ[R] S.X₂.carrier)
    (hs : S.g.hom.f.hom.comp s = LinearMap.id) (x : LinearMap.ker S.X₃.frobeniusSubOne) :
    (∃ y : S.X₂.carrier, S.X₂.frobenius y = y ∧ S.g.hom.f y = x.val) ↔
      ∃ z : S.X₁.carrier, S.X₁.frobenius z - z = splittingCocycle hS s hs x := by
  rw [← connecting_eq_zero_iff hS, connecting_eq_splittingCocycle hS s hs,
    Submodule.Quotient.mk_eq_zero]
  simp only [LinearMap.mem_range, frobeniusSubOne_apply]

/-- If the quotient has a basis of fixed vectors, the sequence splits as difference
modules exactly when the connecting map vanishes. -/
theorem connecting_eq_zero_iff_of_fixed_basis {ι : Type*}
    (b : Module.Basis ι R S.X₃.carrier) (hb : ∀ i, S.X₃.frobenius (b i) = b i) :
    connecting hS = 0 ↔ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  constructor
  · intro hd
    have hl (i : ι) := (connecting_eq_zero_iff hS
      ⟨b i, (mem_ker_frobeniusSubOne _).mpr (hb i)⟩).mp (by rw [hd]; rfl)
    choose y hy hg using hl
    let s := b.constr R y
    have hfr : s.comp S.X₃.frobenius = S.X₂.frobenius.comp s := by
      apply b.ext
      intro i
      simp only [LinearMap.comp_apply, hb, s, Module.Basis.constr_basis, hy]
    refine ⟨homMkOfFrobenius (ModuleCat.ofHom s) (LinearMap.congr_fun hfr), hom_ext ?_⟩
    apply ModuleCat.hom_ext
    rw [comp_hom_f, homMkOfFrobenius_hom_f, id_hom_f, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, ModuleCat.hom_id]
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.id_apply, show s (b i) = y i from b.constr_basis R y i]
    exact hg i
  · rintro ⟨s, hs⟩
    apply LinearMap.ext
    intro x
    apply (connecting_eq_zero_iff hS x).mpr
    refine ⟨s.hom.f x.val, ?_, ?_⟩
    · rw [← map_frobenius, (mem_ker_frobeniusSubOne _).mp x.prop]
    · exact congrArg (fun f => f.hom.f x.val) hs

end

end TauCeti.FrobeniusModuleCat
