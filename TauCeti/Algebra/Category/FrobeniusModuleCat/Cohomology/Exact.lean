/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Extension
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Module.SnakeLemma

/-!
# The six-term exact sequence of difference cohomology

For a short exact sequence of difference modules over a ring with endomorphism whose scalar
extension preserves finite limits,
apply the snake lemma to Frobenius minus the identity over the fixed ring.
This gives the sequence of fixed vectors, followed by the sequence of coinvariants.

* `frobeniusConnecting_apply` computes the connecting map using any lift.
* `frobeniusConnecting_eq_splittingCocycle` identifies it with evaluation of a splitting
  cocycle whenever a linear splitting exists.
* `frobeniusConnecting_naturality` transports the obstruction along a morphism of sequences.
* `exists_fixed_lift_iff_of_splitting` gives the difference equation for lifting a
  fixed vector through an extension.
* `frobeniusConnecting_eq_zero_iff_of_fixed_basis` detects splitting when the quotient has a
  basis of fixed vectors.

The connecting map uses the convention `Φ - 1` throughout.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Appendix A.7.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.FrobeniusModuleCat

universe u

variable {R : Type u} [CommRing R]

namespace TauCeti.FrobeniusModuleCat

variable {σ : R →+* R} {M N P : FrobeniusModuleCat σ}

private theorem injective_restrictScalarsHom_iff (f : M ⟶ N) :
    Function.Injective (restrictScalarsHom f).hom ↔ Function.Injective f.hom.f := by
  rw [coe_restrictScalarsHom]

private theorem surjective_restrictScalarsHom_iff (f : M ⟶ N) :
    Function.Surjective (restrictScalarsHom f).hom ↔ Function.Surjective f.hom.f := by
  rw [coe_restrictScalarsHom]

/-- Injective maps induce injections on fixed vectors. -/
theorem kerMap_injective (f : M ⟶ N) (hf : Function.Injective f.hom.f) :
    Function.Injective (kerMap f) := by
  have hf := (injective_restrictScalarsHom_iff f).mpr hf
  rw [kerMap_def]
  exact LinearMap.injective_restrict (f := (restrictScalarsHom f).hom)
    (q := LinearMap.ker N.frobeniusSubOne) hf
    (fun _ hx ↦ ker_frobeniusSubOne_le_comap f hx)

/-- Surjective maps induce surjections on coinvariants. -/
theorem cokerMap_surjective (f : M ⟶ N) (hf : Function.Surjective f.hom.f) :
    Function.Surjective (cokerMap f) := by
  have hf := (surjective_restrictScalarsHom_iff f).mpr hf
  rw [cokerMap_def]
  exact Submodule.mapQ_surjective _ _ (restrictScalarsHom f).hom
    (range_frobeniusSubOne_le_comap f) hf

variable (f : M ⟶ N) (g : N ⟶ P)
  (h : Function.Exact (restrictScalarsHom f).hom (restrictScalarsHom g).hom)

include h in
/-- Left exactness on fixed vectors needs only underlying left exactness. -/
theorem exact_kerMap (hf : Function.Injective f.hom.f) :
    Function.Exact (kerMap f) (kerMap g) := by
  have hf := (injective_restrictScalarsHom_iff f).mpr hf
  rw [kerMap_def, kerMap_def]
  exact h.restrict_ker hf (restrictScalarsHom_comp_frobeniusSubOne f)
    (restrictScalarsHom_comp_frobeniusSubOne g)

include h in
/-- Right exactness on coinvariants needs only underlying right exactness. -/
theorem exact_cokerMap (hg : Function.Surjective g.hom.f) :
    Function.Exact (cokerMap f) (cokerMap g) := by
  have hg := (surjective_restrictScalarsHom_iff g).mpr hg
  rw [cokerMap_def, cokerMap_def]
  exact h.mapQ_range hg (restrictScalarsHom_comp_frobeniusSubOne f)
    (restrictScalarsHom_comp_frobeniusSubOne g)

noncomputable section

section Endomorphism

variable {σ : R →+* R} [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
  {S : ShortComplex (FrobeniusModuleCat σ)} (hS : S.ShortExact)

include hS in
private theorem forgetShort : (S.map (TauCeti.FrobeniusModuleCat.forget σ)).ShortExact :=
  hS.map_of_exact _

include hS in
/-- The underlying sequence stays exact over the fixed ring. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.frobeniusModuleCat_exact_restrictScalarsHom :
    Function.Exact (restrictScalarsHom S.f).hom (restrictScalarsHom S.g).hom := by
  rw [coe_restrictScalarsHom, coe_restrictScalarsHom]
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (forgetShort hS).exact
  simp only [ShortComplex.map_f, ShortComplex.map_g, forget_map] at h
  exact h

include hS in
/-- The first arrow is injective on the underlying modules. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.frobeniusModuleCat_injective_f :
    Function.Injective S.f.hom.f :=
  (forgetShort hS).moduleCat_injective_f

include hS in
/-- The second arrow is surjective on the underlying modules. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.frobeniusModuleCat_surjective_g :
    Function.Surjective S.g.hom.f :=
  (forgetShort hS).moduleCat_surjective_g

/-- The connecting map from fixed vectors of the quotient to coinvariants of the submodule. -/
def frobeniusConnecting :
    LinearMap.ker S.X₃.frobeniusSubOne →ₗ[σ.eqLocus (RingHom.id R)]
      S.X₁.carrier ⧸ LinearMap.range S.X₁.frobeniusSubOne :=
  hS.frobeniusModuleCat_exact_restrictScalarsHom.snakeδ
    hS.frobeniusModuleCat_exact_restrictScalarsHom
    ((surjective_restrictScalarsHom_iff S.g).mpr hS.frobeniusModuleCat_surjective_g)
    ((injective_restrictScalarsHom_iff S.f).mpr hS.frobeniusModuleCat_injective_f)
    (restrictScalarsHom_comp_frobeniusSubOne S.f) (restrictScalarsHom_comp_frobeniusSubOne S.g)

/-- Exactness at the fixed vectors of the quotient. -/
theorem exact_kerMap_frobeniusConnecting :
    Function.Exact (kerMap S.g) (frobeniusConnecting hS) := by
  rw [kerMap_def]
  exact hS.frobeniusModuleCat_exact_restrictScalarsHom.restrict_ker_snakeδ
    hS.frobeniusModuleCat_exact_restrictScalarsHom
    ((surjective_restrictScalarsHom_iff S.g).mpr hS.frobeniusModuleCat_surjective_g)
    ((injective_restrictScalarsHom_iff S.f).mpr hS.frobeniusModuleCat_injective_f)
    (restrictScalarsHom_comp_frobeniusSubOne S.f)
    (restrictScalarsHom_comp_frobeniusSubOne S.g)

/-- Exactness at the coinvariants of the submodule. -/
theorem exact_frobeniusConnecting_cokerMap :
    Function.Exact (frobeniusConnecting hS) (cokerMap S.f) := by
  rw [cokerMap_def]
  exact hS.frobeniusModuleCat_exact_restrictScalarsHom.snakeδ_mapQ_range
    hS.frobeniusModuleCat_exact_restrictScalarsHom
    ((surjective_restrictScalarsHom_iff S.g).mpr hS.frobeniusModuleCat_surjective_g)
    ((injective_restrictScalarsHom_iff S.f).mpr hS.frobeniusModuleCat_injective_f)
    (restrictScalarsHom_comp_frobeniusSubOne S.f)
    (restrictScalarsHom_comp_frobeniusSubOne S.g)

/-- Lift a fixed vector and take the class of its Frobenius difference. -/
theorem frobeniusConnecting_apply (x : LinearMap.ker S.X₃.frobeniusSubOne) (y : S.X₂.carrier)
    (hy : S.g.hom.f y = x) (z : S.X₁.carrier) (hz : S.f.hom.f z = S.X₂.frobenius y - y) :
    frobeniusConnecting hS x = Submodule.Quotient.mk z :=
  hS.frobeniusModuleCat_exact_restrictScalarsHom.snakeδ_apply
    hS.frobeniusModuleCat_exact_restrictScalarsHom
    ((surjective_restrictScalarsHom_iff S.g).mpr hS.frobeniusModuleCat_surjective_g)
    ((injective_restrictScalarsHom_iff S.f).mpr hS.frobeniusModuleCat_injective_f)
    (restrictScalarsHom_comp_frobeniusSubOne S.f)
    (restrictScalarsHom_comp_frobeniusSubOne S.g) x y
      ((restrictScalarsHom_apply _ _).trans hy) z
      ((restrictScalarsHom_apply _ _).trans (hz.trans (frobeniusSubOne_apply _ _).symm))

/-- The connecting map is natural in morphisms of short exact sequences. -/
theorem frobeniusConnecting_naturality {S' : ShortComplex (FrobeniusModuleCat σ)}
    (hS' : S'.ShortExact) (φ : S ⟶ S') (x : LinearMap.ker S.X₃.frobeniusSubOne) :
    cokerMap φ.τ₁ (frobeniusConnecting hS x) = frobeniusConnecting hS' (kerMap φ.τ₃ x) := by
  obtain ⟨y, hy⟩ := hS.frobeniusModuleCat_surjective_g x.val
  obtain ⟨z, hz⟩ :=
    (hS.frobeniusModuleCat_exact_restrictScalarsHom (S.X₂.frobeniusSubOne y)).mp (by
    rw [← LinearMap.comp_apply, restrictScalarsHom_comp_frobeniusSubOne,
      LinearMap.comp_apply, restrictScalarsHom_apply, hy]
    exact x.prop)
  rw [restrictScalarsHom_apply, frobeniusSubOne_apply] at hz
  rw [frobeniusConnecting_apply hS x y hy z hz, cokerMap_mk]
  symm
  refine frobeniusConnecting_apply hS' _ (φ.τ₂.hom.f y) ?_ (φ.τ₁.hom.f z) ?_
  · rw [kerMap_apply_val, ← hy]
    simpa only [comp_hom_f, ModuleCat.comp_apply] using congr($(φ.comm₂₃).hom.f y)
  · have h : S'.f.hom.f (φ.τ₁.hom.f z) = φ.τ₂.hom.f (S.f.hom.f z) :=
      by simpa only [comp_hom_f, ModuleCat.comp_apply] using congr($(φ.comm₁₂).hom.f z)
    rw [h, hz, map_sub, map_frobenius]

/-- The obstruction vanishes exactly when a fixed lift exists. -/
theorem frobeniusConnecting_eq_zero_iff (x : LinearMap.ker S.X₃.frobeniusSubOne) :
    frobeniusConnecting hS x = 0 ↔
      ∃ y : S.X₂.carrier, S.X₂.frobenius y = y ∧ S.g.hom.f y = x.val := by
  rw [exact_kerMap_frobeniusConnecting hS x]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (mem_ker_frobeniusSubOne _).mp y.prop, (kerMap_apply_val S.g y).symm⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨⟨y, (mem_ker_frobeniusSubOne _).mpr hy⟩, Subtype.ext ((kerMap_apply_val S.g _).trans hx)⟩

/-- A horizontal section provides fixed lifts, so the connecting map vanishes. -/
theorem frobeniusConnecting_eq_zero_of_section (s : S.X₃ ⟶ S.X₂) (hs : s ≫ S.g = 𝟙 S.X₃) :
    frobeniusConnecting hS = 0 := by
  apply LinearMap.ext
  intro x
  apply (frobeniusConnecting_eq_zero_iff hS x).mpr
  refine ⟨s.hom.f x.val, ?_, ?_⟩
  · rw [← map_frobenius, (mem_ker_frobeniusSubOne _).mp x.prop]
  · simpa only [comp_hom_f, id_hom_f, ModuleCat.comp_apply, ModuleCat.id_apply] using
      congr($(hs).hom.f x.val)

/-- If the quotient has a basis of fixed vectors, the sequence splits as difference
modules exactly when the connecting map vanishes. -/
theorem frobeniusConnecting_eq_zero_iff_of_fixed_basis {ι : Type*}
    (b : Module.Basis ι R S.X₃.carrier) (hb : ∀ i, S.X₃.frobenius (b i) = b i) :
    frobeniusConnecting hS = 0 ↔ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  constructor
  · intro hd
    have hl (i : ι) := (frobeniusConnecting_eq_zero_iff hS
      ⟨b i, (mem_ker_frobeniusSubOne _).mpr (hb i)⟩).mp (by rw [hd, LinearMap.zero_apply])
    choose y hy hg using hl
    let s := b.constr R y
    have hfr : s.comp S.X₃.frobenius = S.X₂.frobenius.comp s := by
      apply b.ext
      intro i
      simp only [LinearMap.comp_apply, hb, s, Module.Basis.constr_basis, hy]
    refine ⟨homMkOfFrobenius (ModuleCat.ofHom s) (LinearMap.congr_fun hfr),
      FrobeniusModuleCat.hom_ext ?_⟩
    apply ModuleCat.hom_ext
    simp only [comp_hom_f, homMkOfFrobenius_hom_f, id_hom_f, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, ModuleCat.hom_id]
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
    exact hg i
  · rintro ⟨s, hs⟩
    exact frobeniusConnecting_eq_zero_of_section hS s hs

end Endomorphism

variable {σ : R ≃+* R}
  {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)

/-- A splitting cocycle evaluated at a fixed vector represents its connecting class. -/
theorem frobeniusConnecting_eq_splittingCocycle (s : S.X₃.carrier →ₗ[R] S.X₂.carrier)
    (hs : S.g.hom.f.hom.comp s = LinearMap.id) (x : LinearMap.ker S.X₃.frobeniusSubOne) :
    frobeniusConnecting hS x = Submodule.Quotient.mk (splittingCocycle hS s hs x) := by
  refine frobeniusConnecting_apply hS x (s x) (LinearMap.congr_fun hs _) _ ?_
  have hx : S.X₃.frobeniusEquiv.symm x.val = x.val :=
    S.X₃.frobeniusEquiv.symm_apply_eq.mpr
      ((frobeniusEquiv_apply _ _).trans ((mem_ker_frobeniusSubOne _).mp x.prop)).symm
  rw [map_splittingCocycle, hx]

/-- A fixed lift exists exactly when the splitting cocycle value is a Frobenius difference. -/
theorem exists_fixed_lift_iff_of_splitting (s : S.X₃.carrier →ₗ[R] S.X₂.carrier)
    (hs : S.g.hom.f.hom.comp s = LinearMap.id) (x : LinearMap.ker S.X₃.frobeniusSubOne) :
    (∃ y : S.X₂.carrier, S.X₂.frobenius y = y ∧ S.g.hom.f y = x.val) ↔
      ∃ z : S.X₁.carrier, S.X₁.frobenius z - z = splittingCocycle hS s hs x := by
  rw [← frobeniusConnecting_eq_zero_iff hS, frobeniusConnecting_eq_splittingCocycle hS s hs,
    Submodule.Quotient.mk_eq_zero]
  simp only [LinearMap.mem_range, frobeniusSubOne_apply]

end

variable {σ : R ≃+* R}

/-- For the extension defined by a cocycle, evaluate that cocycle on fixed vectors. -/
@[simp] theorem frobeniusConnecting_cocycleExtension (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) (x : LinearMap.ker N.frobeniusSubOne) :
    frobeniusConnecting (cocycleExtensionShortComplex_shortExact M N c) x =
      Submodule.Quotient.mk (c x) := by
  have h := frobeniusConnecting_eq_splittingCocycle (cocycleExtensionShortComplex_shortExact M N c)
    (LinearMap.inr R M.carrier N.carrier) (cocycleExtensionShortComplex_g_comp_inr M N c) x
  rw [splittingCocycle_cocycleExtension] at h
  exact h

end TauCeti.FrobeniusModuleCat
