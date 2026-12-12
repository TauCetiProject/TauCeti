/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Pullback
public import Mathlib.Algebra.Homology.ShortComplex.Pushout
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Hom
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Extensions of invertible difference modules and splitting cocycles

Let `σ` be a ring automorphism of a commutative ring `R`. For a short exact sequence
`S : 0 → M → E → N → 0` of linearized Frobenius modules over `(R, σ)` with invertible Frobenius
maps and an `R`-linear splitting `s : N →ₗ[R] E`, the difference operator `Φ_E ∘ s ∘ Φ_N⁻¹ - s`
lands in the image of `M ↪ E`, defining an `R`-linear *splitting cocycle*
`splittingCocycle hS s hs : N →ₗ[R] M`.

Conversely, any `R`-linear map `c : N →ₗ[R] M` defines an extension
`cocycleExtensionShortComplex M N c` with underlying module `M × N` and Frobenius
`(m, n) ↦ (Φ_M m + c (Φ_N n), Φ_N n)`.

## Main definitions

* `TauCeti.FrobeniusModuleCat.splittingCocycle`: the `R`-linear cocycle `N →ₗ[R] M` attached to
  an `R`-linear splitting of `0 → M → E → N → 0`.
* `TauCeti.FrobeniusModuleCat.cocycleExtension`: the difference module on `M × N` twisted by `c`.
* `TauCeti.FrobeniusModuleCat.cocycleExtensionShortComplex`: the associated extension
  `0 → M → cocycleExtension M N c → N → 0`.
* `TauCeti.FrobeniusModuleCat.cocycleExtensionIsoOfSplitting`: explicit isomorphism between
  `cocycleExtensionShortComplex S.X₁ S.X₃ (splittingCocycle hS s hs)` and `S`.

## Main results

* `TauCeti.FrobeniusModuleCat.splittingCocycle_add_comp`: changing the splitting adds a coboundary
  `homFrobeniusSubOne S.X₃ S.X₁ h`.
* `TauCeti.FrobeniusModuleCat.mk_splittingCocycle_eq_zero_iff`: the class of a splitting cocycle
  vanishes if and only if the sequence splits.
* `TauCeti.FrobeniusModuleCat.exists_iso_cocycleExtension_iff`: two cocycle extensions are
  isomorphic with fixed endpoints if and only if
  `c₁ - c₂ ∈ LinearMap.range (homFrobeniusSubOne N M)`.
* `TauCeti.FrobeniusModuleCat.exists_iso_push_cocycleExtension` and
  `TauCeti.FrobeniusModuleCat.exists_iso_pull_cocycleExtension`: pushouts and pullbacks of cocycle
  extensions are the cocycle extensions of the composite cocycles.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {R : Type u} [CommRing R] {σ : R ≃+* R}

section SplittingCocycle

private theorem comp_homFrobeniusSubOne_eq_zero
    {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))}
    (s : S.X₃.carrier →ₗ[R] S.X₂.carrier) (hs : S.g.hom.f.hom.comp s = LinearMap.id) :
    ModuleCat.ofHom (homFrobeniusSubOne S.X₃ S.X₂ s) ≫ S.g.hom.f = 0 := by
  ext n
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, homFrobeniusSubOne_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  have hs' : ∀ x, S.g.hom.f.hom (s x) = x := fun x ↦ LinearMap.congr_fun hs x
  rw [map_sub]
  -- Read `S.g` on the underlying modules, where `map_frobenius` applies.
  change S.g.hom.f (S.X₂.frobenius (s (S.X₃.frobeniusEquiv.symm n))) - S.g.hom.f (s n) = 0
  rw [map_frobenius S.g, hs', S.X₃.frobenius_frobeniusEquiv_symm, hs', sub_self]

/-- The `R`-linear splitting cocycle `S.X₃ →ₗ[R] S.X₁` associated to a short exact sequence `S` of
difference modules and an `R`-linear splitting `s : S.X₃ →ₗ[R] S.X₂`. -/
def splittingCocycle {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)
    (s : S.X₃.carrier →ₗ[R] S.X₂.carrier) (hs : S.g.hom.f.hom.comp s = LinearMap.id) :
    S.X₃.carrier →ₗ[R] S.X₁.carrier :=
  have := hS.mono_f
  have := hS.epi_g
  have := (hS.map (forget (σ : R →+* R))).mono_f
  ((hS.map (forget (σ : R →+* R))).exact.lift
    (ModuleCat.ofHom (homFrobeniusSubOne S.X₃ S.X₂ s))
    (comp_homFrobeniusSubOne_eq_zero s hs)).hom

/-- Defining equation of the splitting cocycle on elements. -/
@[simp]
theorem map_splittingCocycle {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))}
    (hS : S.ShortExact) (s : S.X₃.carrier →ₗ[R] S.X₂.carrier)
    (hs : S.g.hom.f.hom.comp s = LinearMap.id) (n : S.X₃.carrier) :
    S.f.hom.f (splittingCocycle hS s hs n) =
      S.X₂.frobenius (s (S.X₃.frobeniusEquiv.symm n)) - s n := by
  have := hS.mono_f
  have := hS.epi_g
  let hSf := hS.map (forget (σ : R →+* R))
  have := hSf.mono_f
  have hlift := hSf.exact.lift_f (ModuleCat.ofHom (homFrobeniusSubOne S.X₃ S.X₂ s))
    (comp_homFrobeniusSubOne_eq_zero s hs)
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hlift) n).trans
    (homFrobeniusSubOne_apply s n)

/-- Categorical form of `map_splittingCocycle`. -/
theorem comp_splittingCocycle {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))}
    (hS : S.ShortExact) (s : S.X₃.carrier →ₗ[R] S.X₂.carrier)
    (hs : S.g.hom.f.hom.comp s = LinearMap.id) :
    S.f.hom.f.hom.comp (splittingCocycle hS s hs) = homFrobeniusSubOne S.X₃ S.X₂ s :=
  LinearMap.ext fun n ↦ (map_splittingCocycle hS s hs n).trans (homFrobeniusSubOne_apply s n).symm

/-- Uniqueness of the splitting cocycle: any `c` satisfying
`S.f.hom.f.hom.comp c = homFrobeniusSubOne S.X₃ S.X₂ s` equals `splittingCocycle hS s hs`. -/
theorem splittingCocycle_unique {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))}
    (hS : S.ShortExact) (s : S.X₃.carrier →ₗ[R] S.X₂.carrier)
    (hs : S.g.hom.f.hom.comp s = LinearMap.id) (c : S.X₃.carrier →ₗ[R] S.X₁.carrier)
    (hc : S.f.hom.f.hom.comp c = homFrobeniusSubOne S.X₃ S.X₂ s) :
    c = splittingCocycle hS s hs := by
  have := hS.mono_f
  have := hS.epi_g
  apply LinearMap.ext
  intro n
  have hinj : Function.Injective S.f.hom.f := (hS.map (forget (σ : R →+* R))).moduleCat_injective_f
  apply hinj
  rw [map_splittingCocycle hS s hs]
  exact (LinearMap.congr_fun hc n).trans (homFrobeniusSubOne_apply s n)

/-- Changing the `R`-linear splitting by `S.f ∘ h` changes the splitting cocycle by
`homFrobeniusSubOne S.X₃ S.X₁ h`. -/
theorem splittingCocycle_add_comp {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))}
    (hS : S.ShortExact) (s : S.X₃.carrier →ₗ[R] S.X₂.carrier)
    (hs : S.g.hom.f.hom.comp s = LinearMap.id) (h : S.X₃.carrier →ₗ[R] S.X₁.carrier)
    (hs' : S.g.hom.f.hom.comp (s + S.f.hom.f.hom.comp h) = LinearMap.id) :
    splittingCocycle hS (s + S.f.hom.f.hom.comp h) hs' =
      splittingCocycle hS s hs + homFrobeniusSubOne S.X₃ S.X₁ h := by
  symm
  apply splittingCocycle_unique hS (s + S.f.hom.f.hom.comp h) hs'
  ext n
  rw [LinearMap.comp_apply, LinearMap.add_apply, map_add, map_splittingCocycle,
    homFrobeniusSubOne_apply, homFrobeniusSubOne_apply, map_sub, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_add,
    ← map_frobenius S.f]
  abel

/-- Two `R`-linear splittings define the same class in the cokernel of
`homFrobeniusSubOne S.X₃ S.X₁`. -/
theorem mk_splittingCocycle_eq_of_splitting
    {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)
    (s s' : S.X₃.carrier →ₗ[R] S.X₂.carrier)
    (hs : S.g.hom.f.hom.comp s = LinearMap.id) (hs' : S.g.hom.f.hom.comp s' = LinearMap.id) :
    (Submodule.Quotient.mk (splittingCocycle hS s hs) :
        (S.X₃.carrier →ₗ[R] S.X₁.carrier) ⧸
          LinearMap.range (homFrobeniusSubOne S.X₃ S.X₁)) =
      Submodule.Quotient.mk (splittingCocycle hS s' hs') := by
  have := hS.mono_f
  have := hS.epi_g
  have := (hS.map (forget (σ : R →+* R))).mono_f
  let d := ModuleCat.ofHom (s' - s)
  have hd : d ≫ S.g.hom.f = 0 := by
    ext n
    simp only [d, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.sub_apply, ModuleCat.hom_zero, LinearMap.zero_apply, map_sub]
    -- Regroup the evaluations as composites of linear maps.
    change (S.g.hom.f.hom.comp s') n - (S.g.hom.f.hom.comp s) n = 0
    rw [hs', hs, LinearMap.id_apply, sub_self]
  let h : S.X₃.carrier →ₗ[R] S.X₁.carrier :=
    ((hS.map (forget (σ : R →+* R))).exact.lift d hd).hom
  have hs'_eq : s' = s + S.f.hom.f.hom.comp h := by
    ext n
    have hlift := (hS.map (forget (σ : R →+* R))).exact.lift_f d hd
    have hfn := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hlift) n
    dsimp only [d] at hfn
    -- The lift `h` is read on elements of the underlying modules.
    change S.f.hom.f (h n) = (s' - s) n at hfn
    rw [LinearMap.sub_apply] at hfn
    rw [LinearMap.add_apply, LinearMap.comp_apply]
    -- Evaluate the composite of linear maps at `n`.
    change s' n = s n + S.f.hom.f (h n)
    rw [hfn]
    abel
  have hc : splittingCocycle hS s' hs' =
      splittingCocycle hS s hs + homFrobeniusSubOne S.X₃ S.X₁ h := by
    have hcomp : S.g.hom.f.hom.comp (s + S.f.hom.f.hom.comp h) = LinearMap.id := by
      rw [← hs'_eq]
      exact hs'
    rw [← splittingCocycle_add_comp hS s hs h hcomp]
    congr 1
  rw [hc, Submodule.Quotient.mk_add,
    (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ h), add_zero]

/-- A splitting cocycle lies in the image of `homFrobeniusSubOne` if and only if the short exact
sequence splits in `FrobeniusModuleCat`. -/
theorem mk_splittingCocycle_eq_zero_iff
    {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)
    (s : S.X₃.carrier →ₗ[R] S.X₂.carrier) (hs : S.g.hom.f.hom.comp s = LinearMap.id) :
    (Submodule.Quotient.mk (splittingCocycle hS s hs) :
        (S.X₃.carrier →ₗ[R] S.X₁.carrier) ⧸
          LinearMap.range (homFrobeniusSubOne S.X₃ S.X₁)) = 0 ↔
      ∃ σ₀ : S.X₃ ⟶ S.X₂, σ₀ ≫ S.g = 𝟙 S.X₃ := by
  constructor
  · intro hz
    obtain ⟨h, hh⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    let s₀ : S.X₃.carrier →ₗ[R] S.X₂.carrier := s - S.f.hom.f.hom.comp h
    have hs₀ : ∀ n, S.g.hom.f (s₀ n) = n := fun n ↦ by
      simp only [s₀, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      -- `S.g` after `S.f` is the composite morphism, read on elements.
      change S.g.hom.f (s n) - (S.f ≫ S.g).hom.f (h n) = n
      have hzfg : (S.f ≫ S.g).hom.f (h n) = 0 := by simp [S.zero]
      rw [hzfg, sub_zero]
      exact LinearMap.congr_fun hs n
    have hfr : ∀ n, s₀ (S.X₃.frobenius n) = S.X₂.frobenius (s₀ n) := fun n ↦ by
      have hm := LinearMap.congr_fun (comp_splittingCocycle hS s hs) (S.X₃.frobenius n)
      have hmn := LinearMap.congr_fun hh (S.X₃.frobenius n)
      simp only [LinearMap.comp_apply, homFrobeniusSubOne_apply,
        S.X₃.frobeniusEquiv_symm_frobenius] at hm hmn
      have hm' : S.f.hom.f (S.X₁.frobenius (h n) - h (S.X₃.frobenius n)) =
          S.X₂.frobenius (s n) - s (S.X₃.frobenius n) := hmn ▸ hm
      rw [map_sub] at hm'
      -- Unfold `s₀` on both sides.
      change s (S.X₃.frobenius n) - S.f.hom.f (h (S.X₃.frobenius n)) =
        S.X₂.frobenius (s n - S.f.hom.f (h n))
      rw [map_sub, ← map_frobenius S.f (h n)]
      exact sub_eq_sub_iff_add_eq_add.mpr <|
        (add_comm _ _).trans (sub_eq_sub_iff_add_eq_add.mp hm')
    refine ⟨homMkOfFrobenius (ModuleCat.ofHom s₀) hfr, hom_ext <| by
      ext n
      simpa using hs₀ n⟩
  · rintro ⟨σ₀, hσ₀⟩
    have hσ₀' : S.g.hom.f.hom.comp σ₀.hom.f.hom = LinearMap.id := by
      ext n
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun φ ↦ φ.hom.f) hσ₀)) n
    rw [mk_splittingCocycle_eq_of_splitting hS s σ₀.hom.f.hom hs hσ₀']
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨0, ?_⟩
    rw [map_zero]
    refine splittingCocycle_unique hS σ₀.hom.f.hom hσ₀' 0 ?_
    ext n
    rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, homFrobeniusSubOne_apply]
    -- Read the morphism `σ₀` on the underlying modules.
    change 0 = S.X₂.frobenius (σ₀.hom.f (S.X₃.frobeniusEquiv.symm n)) - σ₀.hom.f n
    rw [← map_frobenius σ₀, S.X₃.frobenius_frobeniusEquiv_symm, sub_self]

end SplittingCocycle

section CocycleExtension

/-- The Frobenius automorphism on `M × N` twisted by a cocycle `c : N →ₗ[R] M`. -/
def cocycleExtensionFrobeniusEquiv (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) :
    (M.carrier × N.carrier) ≃ₛₗ[(σ : R →+* R)] (M.carrier × N.carrier) where
  toFun p := (M.frobenius p.1 + c (N.frobenius p.2), N.frobenius p.2)
  invFun q := (M.frobeniusEquiv.symm (q.1 - c q.2), N.frobeniusEquiv.symm q.2)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' r p := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smulₛₗ, map_smul, smul_add]
    · simp only [Prod.smul_snd, LinearMap.map_smulₛₗ]
  left_inv p := by
    ext
    · simp only [add_sub_cancel_right, M.frobeniusEquiv_symm_frobenius]
    · exact N.frobeniusEquiv_symm_frobenius p.2
  right_inv q := by
    ext
    · simp only [N.frobenius_frobeniusEquiv_symm, M.frobenius_frobeniusEquiv_symm,
        sub_add_cancel]
    · exact N.frobenius_frobeniusEquiv_symm q.2

@[simp]
theorem cocycleExtensionFrobeniusEquiv_apply (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) (p : M.carrier × N.carrier) :
    cocycleExtensionFrobeniusEquiv M N c p =
      (M.frobenius p.1 + c (N.frobenius p.2), N.frobenius p.2) :=
  (rfl)

@[simp]
theorem cocycleExtensionFrobeniusEquiv_symm_apply (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) (q : M.carrier × N.carrier) :
    (cocycleExtensionFrobeniusEquiv M N c).symm q =
      (M.frobeniusEquiv.symm (q.1 - c q.2), N.frobeniusEquiv.symm q.2) :=
  (rfl)

/-- The extension of difference modules on `M × N` defined by a cocycle `c : N →ₗ[R] M`. -/
@[expose, implicit_reducible]
def cocycleExtension (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) :
    FrobeniusModuleCat (σ : R →+* R) where
  carrier := ModuleCat.of R (M.carrier × N.carrier)
  linearization :=
    (ModuleCat.extendScalarsIsoEquivSemilinearEquiv σ (ModuleCat.of R (M.carrier × N.carrier))
        (ModuleCat.of R (M.carrier × N.carrier))).symm
      (cocycleExtensionFrobeniusEquiv M N c :
        ModuleCat.of R (M.carrier × N.carrier) ≃ₛₗ[(σ : R →+* R)]
          ModuleCat.of R (M.carrier × N.carrier))

@[simp]
theorem cocycleExtension_carrier (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) :
    (cocycleExtension M N c).carrier = ModuleCat.of R (M.carrier × N.carrier) :=
  rfl

/-- The Frobenius of `cocycleExtension M N c` on pairs. This is not a `simp` lemma: `simp` first
rewrites the carrier of `cocycleExtension M N c` to `M × N` with `cocycleExtension_carrier`, so its
left-hand side is not in simp-normal form. -/
theorem cocycleExtension_frobenius (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) (m : M.carrier) (n : N.carrier) :
    (cocycleExtension M N c).frobenius (m, n) =
      (M.frobenius m + c (N.frobenius n), N.frobenius n) := by
  calc
    (cocycleExtension M N c).frobenius (m, n) =
        (cocycleExtension M N c).linearization.hom ((1 : R) ⊗ₜ (m, n)) :=
      (cocycleExtension M N c).frobenius_apply (m, n)
    _ = ((1 : R) • (cocycleExtensionFrobeniusEquiv M N c (m, n) :
          M.carrier × N.carrier)) := by
      dsimp only [cocycleExtension]
      -- The carrier of `cocycleExtension M N c` is `M × N` only after unfolding its definition.
      erw [ModuleCat.extendScalarsIsoEquivSemilinearEquiv_symm_hom_tmul]
    _ = (M.frobenius m + c (N.frobenius n), N.frobenius n) := by
      rw [one_smul, cocycleExtensionFrobeniusEquiv_apply]

instance (M N : FrobeniusModuleCat (σ : R →+* R)) (c : N.carrier →ₗ[R] M.carrier)
    [Module.Finite R M.carrier] [Module.Finite R N.carrier] :
    Module.Finite R (cocycleExtension M N c).carrier :=
  inferInstanceAs (Module.Finite R (M.carrier × N.carrier))

instance (M N : FrobeniusModuleCat (σ : R →+* R)) (c : N.carrier →ₗ[R] M.carrier)
    [Module.Projective R M.carrier] [Module.Projective R N.carrier] :
    Module.Projective R (cocycleExtension M N c).carrier :=
  inferInstanceAs (Module.Projective R (M.carrier × N.carrier))

/-- The inclusion `M ⟶ cocycleExtension M N c`. -/
@[expose] def cocycleExtensionInl (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) : M ⟶ cocycleExtension M N c :=
  homMkOfFrobenius (ModuleCat.ofHom (LinearMap.inl R M.carrier N.carrier)) fun m ↦ by
    -- `LinearMap.inl` sends `m` to the pair `(m, 0)`.
    change (M.frobenius m, 0) = (cocycleExtension M N c).frobenius (m, 0)
    rw [cocycleExtension_frobenius]
    simp

/-- The projection `cocycleExtension M N c ⟶ N`. -/
@[expose] def cocycleExtensionSnd (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) : cocycleExtension M N c ⟶ N :=
  homMkOfFrobenius (ModuleCat.ofHom (LinearMap.snd R M.carrier N.carrier)) fun p ↦ by
    -- `LinearMap.snd` takes the second component of a pair.
    change ((cocycleExtension M N c).frobenius (p.1, p.2)).2 = N.frobenius p.2
    rw [cocycleExtension_frobenius]

@[simp]
theorem cocycleExtensionInl_hom_f (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) :
    (cocycleExtensionInl M N c).hom.f = ModuleCat.ofHom (LinearMap.inl R M.carrier N.carrier) := by
  unfold cocycleExtensionInl
  exact homMkOfFrobenius_hom_f _ _

@[simp]
theorem cocycleExtensionSnd_hom_f (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) :
    (cocycleExtensionSnd M N c).hom.f = ModuleCat.ofHom (LinearMap.snd R M.carrier N.carrier) := by
  unfold cocycleExtensionSnd
  exact homMkOfFrobenius_hom_f _ _

/-- The short complex `0 → M → cocycleExtension M N c → N → 0`. -/
@[expose, reducible, simps! f g]
def cocycleExtensionShortComplex (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) : ShortComplex (FrobeniusModuleCat (σ : R →+* R)) :=
  ShortComplex.mk (cocycleExtensionInl M N c) (cocycleExtensionSnd M N c) <| by
    apply hom_ext
    ext m
    simp

theorem cocycleExtensionShortComplex_g_comp_inr
    (M N : FrobeniusModuleCat (σ : R →+* R)) (c : N.carrier →ₗ[R] M.carrier) :
    (cocycleExtensionShortComplex M N c).g.hom.f.hom.comp
        (LinearMap.inr R M.carrier N.carrier) =
      LinearMap.id := by
  ext n
  simp

/-- The sequence `0 → M → cocycleExtension M N c → N → 0` is short exact. -/
theorem cocycleExtensionShortComplex_shortExact (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) :
    (cocycleExtensionShortComplex M N c).ShortExact := by
  refine ShortExact.reflects_shortExact_of_faithful (forget (σ : R →+* R)) ?_
  exact ShortComplex.Splitting.shortExact
    { r := ModuleCat.ofHom (LinearMap.fst R M.carrier N.carrier)
      s := ModuleCat.ofHom (LinearMap.inr R M.carrier N.carrier)
      f_r := by
        apply ModuleCat.hom_ext
        ext m
        simp only [ShortComplex.map_f, forget_map]
        -- `forget` keeps the underlying linear maps, typed on the carrier of `cocycleExtension`.
        erw [ModuleCat.hom_comp, cocycleExtensionInl_hom_f,
          ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
        rfl
      s_g := by
        apply ModuleCat.hom_ext
        ext n
        simp only [ShortComplex.map_g, forget_map]
        -- `forget` keeps the underlying linear maps, typed on the carrier of `cocycleExtension`.
        erw [ModuleCat.hom_comp, cocycleExtensionSnd_hom_f,
          ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
        rfl
      id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        rintro ⟨m, n⟩
        simp only [ShortComplex.map_f, ShortComplex.map_g, forget_map]
        -- `forget` keeps the underlying linear maps, typed on the carrier of `cocycleExtension`.
        erw [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_comp,
          cocycleExtensionInl_hom_f, cocycleExtensionSnd_hom_f,
          ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
          LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
        apply Prod.ext
        -- The components of `(m, 0) + (0, n)`.
        · change m + 0 = m
          exact add_zero m
        · change 0 + n = n
          exact zero_add n }

/-- In `cocycleExtension M N c`, the inclusion of `c` is the difference operator applied to the
canonical splitting `n ↦ (0, n)`. -/
private theorem cocycleExtensionInl_comp_eq_homFrobeniusSubOne
    (M N : FrobeniusModuleCat (σ : R →+* R)) (c : N.carrier →ₗ[R] M.carrier) :
    (cocycleExtensionInl M N c).hom.f.hom.comp c =
      homFrobeniusSubOne N (cocycleExtension M N c) (LinearMap.inr R M.carrier N.carrier) := by
  ext n
  rw [LinearMap.comp_apply, homFrobeniusSubOne_apply]
  let z : (cocycleExtension M N c).carrier := (0, n)
  have hsub : (cocycleExtension M N c).frobenius (0, N.frobeniusEquiv.symm n) - z =
      (c n, 0) := by
    rw [cocycleExtension_frobenius, map_zero, N.frobenius_frobeniusEquiv_symm, zero_add]
    apply Prod.ext <;> simp [z]
  -- `LinearMap.inr` sends `n` to the pair `(0, n)` in the carrier `M × N`.
  change (cocycleExtensionInl M N c).hom.f (c n) =
    (cocycleExtension M N c).frobenius (0, N.frobeniusEquiv.symm n) - z
  rw [cocycleExtensionInl_hom_f, hsub]
  -- `ModuleCat.ofHom (LinearMap.inl _ _ _)` sends `c n` to `(c n, 0)`.
  rfl

/-- The canonical splitting `n ↦ (0, n)` of `cocycleExtensionShortComplex M N c` has splitting
cocycle `c`. -/
@[simp]
theorem splittingCocycle_cocycleExtension (M N : FrobeniusModuleCat (σ : R →+* R))
    (c : N.carrier →ₗ[R] M.carrier) :
    splittingCocycle (cocycleExtensionShortComplex_shortExact M N c)
        (LinearMap.inr R M.carrier N.carrier)
        (cocycleExtensionShortComplex_g_comp_inr M N c) = c :=
  (splittingCocycle_unique (cocycleExtensionShortComplex_shortExact M N c)
    (LinearMap.inr R M.carrier N.carrier) (cocycleExtensionShortComplex_g_comp_inr M N c) c
    (cocycleExtensionInl_comp_eq_homFrobeniusSubOne M N c)).symm

end CocycleExtension

section Classification

/-- A morphism of short exact sequences of difference modules that is an isomorphism on both
endpoints is an isomorphism. -/
private theorem isIso_of_shortExact_of_isIso₁₃
    {S₁ S₂ : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (φ : S₁ ⟶ S₂)
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (_ : IsIso φ.τ₁) (_ : IsIso φ.τ₃) :
    IsIso φ :=
  have := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ h₁ h₂
  ShortComplex.isIso_of_isIso φ

/-- An extension with an `R`-linear splitting is canonically isomorphic to the cocycle extension
associated to `splittingCocycle hS s hs`. -/
def cocycleExtensionIsoOfSplitting {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))}
    (hS : S.ShortExact) (s : S.X₃.carrier →ₗ[R] S.X₂.carrier)
    (hs : S.g.hom.f.hom.comp s = LinearMap.id) :
    cocycleExtensionShortComplex S.X₁ S.X₃ (splittingCocycle hS s hs) ≅ S :=
  let φ₂ : cocycleExtension S.X₁ S.X₃ (splittingCocycle hS s hs) ⟶ S.X₂ :=
    homMkOfFrobenius (ModuleCat.ofHom (S.f.hom.f.hom.coprod s)) fun p ↦ by
      rcases p with ⟨m, n⟩
      -- Read the morphism on pairs in the carrier `S.X₁ × S.X₃`.
      change (S.f.hom.f.hom.coprod s)
          ((cocycleExtension S.X₁ S.X₃ (splittingCocycle hS s hs)).frobenius (m, n)) =
        S.X₂.frobenius ((S.f.hom.f.hom.coprod s) (m, n))
      rw [cocycleExtension_frobenius, LinearMap.coprod_apply, LinearMap.coprod_apply, map_add,
        map_add]
      -- Split the evaluation of the coproduct map into its two summands.
      change S.f.hom.f (S.X₁.frobenius m) +
          S.f.hom.f (splittingCocycle hS s hs (S.X₃.frobenius n)) + s (S.X₃.frobenius n) =
        S.X₂.frobenius (S.f.hom.f m) + S.X₂.frobenius (s n)
      rw [map_frobenius S.f, map_splittingCocycle hS s hs, S.X₃.frobeniusEquiv_symm_frobenius]
      abel
  have hτ₁ : (cocycleExtensionShortComplex S.X₁ S.X₃ (splittingCocycle hS s hs)).f ≫ φ₂ =
      𝟙 S.X₁ ≫ S.f := by
    apply hom_ext
    ext m
    simp [φ₂]
  have hτ₃ : φ₂ ≫ S.g =
      (cocycleExtensionShortComplex S.X₁ S.X₃ (splittingCocycle hS s hs)).g ≫ 𝟙 S.X₃ := by
    apply hom_ext
    ext p
    rw [Category.comp_id, comp_hom_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      cocycleExtensionShortComplex_g, cocycleExtensionSnd_hom_f]
    simp only [φ₂, homMkOfFrobenius_hom_f, ModuleCat.hom_ofHom]
    rw [LinearMap.coprod_apply, map_add]
    -- `S.g` after `S.f` is the composite morphism, read on elements.
    change (S.f ≫ S.g).hom.f p.1 + S.g.hom.f (s p.2) = p.2
    simp only [S.zero, zero_hom_f, ModuleCat.hom_zero, LinearMap.zero_apply, zero_add]
    exact LinearMap.congr_fun hs p.2
  let φ : cocycleExtensionShortComplex S.X₁ S.X₃ (splittingCocycle hS s hs) ⟶ S :=
    ⟨𝟙 S.X₁, φ₂, 𝟙 S.X₃, hτ₁.symm, hτ₃⟩
  have := isIso_of_shortExact_of_isIso₁₃ φ (cocycleExtensionShortComplex_shortExact _ _ _) hS
    (IsIso.id _) (IsIso.id _)
  asIso φ

@[simp]
theorem cocycleExtensionIsoOfSplitting_hom_τ₁
    {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)
    (s : S.X₃.carrier →ₗ[R] S.X₂.carrier) (hs : S.g.hom.f.hom.comp s = LinearMap.id) :
    (cocycleExtensionIsoOfSplitting hS s hs).hom.τ₁ = 𝟙 S.X₁ := by
  unfold cocycleExtensionIsoOfSplitting
  -- `asIso φ` has hom `φ`, whose end components are identities.
  rfl

@[simp]
theorem cocycleExtensionIsoOfSplitting_hom_τ₂_hom_f
    {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)
    (s : S.X₃.carrier →ₗ[R] S.X₂.carrier) (hs : S.g.hom.f.hom.comp s = LinearMap.id) :
    (cocycleExtensionIsoOfSplitting hS s hs).hom.τ₂.hom.f =
      ModuleCat.ofHom (S.f.hom.f.hom.coprod s) := by
  unfold cocycleExtensionIsoOfSplitting
  exact homMkOfFrobenius_hom_f _ _

@[simp]
theorem cocycleExtensionIsoOfSplitting_hom_τ₃
    {S : ShortComplex (FrobeniusModuleCat (σ : R →+* R))} (hS : S.ShortExact)
    (s : S.X₃.carrier →ₗ[R] S.X₂.carrier) (hs : S.g.hom.f.hom.comp s = LinearMap.id) :
    (cocycleExtensionIsoOfSplitting hS s hs).hom.τ₃ = 𝟙 S.X₃ := by
  unfold cocycleExtensionIsoOfSplitting
  -- `asIso φ` has hom `φ`, whose end components are identities.
  rfl

private theorem range_homFrobeniusSubOne_of_iso (M N : FrobeniusModuleCat (σ : R →+* R))
    (c₁ c₂ : N.carrier →ₗ[R] M.carrier)
    (e : cocycleExtensionShortComplex M N c₁ ≅ cocycleExtensionShortComplex M N c₂)
    (h₁ : e.hom.τ₁ = 𝟙 M) (h₃ : e.hom.τ₃ = 𝟙 N) :
    c₁ - c₂ ∈ LinearMap.range (homFrobeniusSubOne N M) := by
  let s : N.carrier →ₗ[R] (cocycleExtension M N c₁).carrier := LinearMap.inr R _ _
  let s' : N.carrier →ₗ[R] (cocycleExtension M N c₂).carrier := e.hom.τ₂.hom.f.hom.comp s
  have hs' : (cocycleExtensionSnd M N c₂).hom.f.hom.comp s' = LinearMap.id := by
    have hcomm := congrArg (fun φ ↦ φ.hom.f.hom.comp s) e.hom.comm₂₃
    simp only [h₃, Category.comp_id, comp_hom_f, ModuleCat.hom_comp, LinearMap.comp_assoc]
      at hcomm
    exact hcomm.trans (cocycleExtensionShortComplex_g_comp_inr M N c₁)
  have hc₂ : splittingCocycle (cocycleExtensionShortComplex_shortExact M N c₂) s' hs' = c₁ := by
    refine (splittingCocycle_unique (cocycleExtensionShortComplex_shortExact M N c₂) s' hs' c₁
      ?_).symm
    have hcomm := congrArg (fun φ ↦ φ.hom.f.hom.comp c₁) e.hom.comm₁₂
    simp only [h₁, Category.id_comp, comp_hom_f, ModuleCat.hom_comp, LinearMap.comp_assoc]
      at hcomm
    rw [hcomm, cocycleExtensionInl_comp_eq_homFrobeniusSubOne, comp_homFrobeniusSubOne]
  have hq := mk_splittingCocycle_eq_of_splitting (cocycleExtensionShortComplex_shortExact M N c₂)
    s' (LinearMap.inr R M.carrier N.carrier) hs' (cocycleExtensionShortComplex_g_comp_inr M N c₂)
  rw [hc₂, splittingCocycle_cocycleExtension, ← sub_eq_zero, ← Submodule.Quotient.mk_sub] at hq
  exact (Submodule.Quotient.mk_eq_zero _).mp hq

private theorem exists_iso_cocycleExtension_of_sub (M N : FrobeniusModuleCat (σ : R →+* R))
    (c₁ c₂ : N.carrier →ₗ[R] M.carrier)
    (hc : c₁ - c₂ ∈ LinearMap.range (homFrobeniusSubOne N M)) :
    ∃ e : cocycleExtensionShortComplex M N c₁ ≅ cocycleExtensionShortComplex M N c₂,
      e.hom.τ₁ = 𝟙 M ∧ e.hom.τ₃ = 𝟙 N := by
  obtain ⟨h, hh⟩ := hc
  let φ₂ : cocycleExtension M N c₁ ⟶ cocycleExtension M N c₂ :=
    homMkOfFrobenius (ModuleCat.ofHom
      ((LinearMap.fst R M.carrier N.carrier + h.comp (LinearMap.snd R M.carrier N.carrier)).prod
        (LinearMap.snd R M.carrier N.carrier))) fun p ↦ by
      rcases p with ⟨m, n⟩
      have hhn := LinearMap.congr_fun hh (N.frobenius n)
      simp only [homFrobeniusSubOne_apply, N.frobeniusEquiv_symm_frobenius,
        LinearMap.sub_apply] at hhn
      -- Read the morphism on pairs in the carrier `M × N`.
      change ((LinearMap.fst R M.carrier N.carrier +
          h.comp (LinearMap.snd R M.carrier N.carrier)).prod
          (LinearMap.snd R M.carrier N.carrier))
          ((cocycleExtension M N c₁).frobenius (m, n)) =
        (cocycleExtension M N c₂).frobenius (m + h n, n)
      rw [cocycleExtension_frobenius, cocycleExtension_frobenius]
      -- Evaluate the product map componentwise.
      change (M.frobenius m + c₁ (N.frobenius n) + h (N.frobenius n), N.frobenius n) =
        (M.frobenius (m + h n) + c₂ (N.frobenius n), N.frobenius n)
      apply Prod.ext
      · dsimp only
        rw [map_add]
        have hsum := sub_eq_sub_iff_add_eq_add.mp hhn
        rw [add_assoc, ← hsum, ← add_assoc]
      · rfl
  let φ : cocycleExtensionShortComplex M N c₁ ⟶ cocycleExtensionShortComplex M N c₂ :=
    ⟨𝟙 M, φ₂, 𝟙 N,
      by apply hom_ext; ext m; simp [φ₂],
      by apply hom_ext; ext p; simp [φ₂]⟩
  have := isIso_of_shortExact_of_isIso₁₃ φ (cocycleExtensionShortComplex_shortExact M N c₁)
    (cocycleExtensionShortComplex_shortExact M N c₂) (IsIso.id _) (IsIso.id _)
  exact ⟨asIso φ, rfl, rfl⟩

/-- Two cocycle extensions `c₁, c₂ : N →ₗ[R] M` are isomorphic with identity endpoint maps if
and only if `c₁ - c₂ ∈ LinearMap.range (homFrobeniusSubOne N M)`. -/
theorem exists_iso_cocycleExtension_iff (M N : FrobeniusModuleCat (σ : R →+* R))
    (c₁ c₂ : N.carrier →ₗ[R] M.carrier) :
    (∃ e : cocycleExtensionShortComplex M N c₁ ≅ cocycleExtensionShortComplex M N c₂,
        e.hom.τ₁ = 𝟙 M ∧ e.hom.τ₃ = 𝟙 N) ↔
      c₁ - c₂ ∈ LinearMap.range (homFrobeniusSubOne N M) :=
  ⟨fun ⟨e, h₁, h₃⟩ ↦ range_homFrobeniusSubOne_of_iso M N c₁ c₂ e h₁ h₃,
    exists_iso_cocycleExtension_of_sub M N c₁ c₂⟩

private def cocycleExtensionPushMap {M M' N : FrobeniusModuleCat (σ : R →+* R)}
    (c : N.carrier →ₗ[R] M.carrier) (u : M ⟶ M') :
    cocycleExtension M N c ⟶ cocycleExtension M' N (u.hom.f.hom.comp c) :=
  homMkOfFrobenius (ModuleCat.ofHom
    ((u.hom.f.hom.comp (LinearMap.fst R M.carrier N.carrier)).prod
      (LinearMap.snd R M.carrier N.carrier))) fun p ↦ by
    rcases p with ⟨m, n⟩
    -- Evaluate the product map componentwise on the carrier `M × N`.
    change (u.hom.f ((cocycleExtension M N c).frobenius (m, n)).1,
        ((cocycleExtension M N c).frobenius (m, n)).2) =
      (cocycleExtension M' N (u.hom.f.hom.comp c)).frobenius (u.hom.f m, n)
    rw [cocycleExtension_frobenius, cocycleExtension_frobenius]
    apply Prod.ext
    · simp only [map_add, ← map_frobenius u, LinearMap.comp_apply]
    · rfl

/-- The pushout of `cocycleExtensionShortComplex M N c` along `u : M ⟶ M'` is isomorphic (fixing
endpoints) to `cocycleExtensionShortComplex M' N (u ∘ c)`. -/
theorem exists_iso_push_cocycleExtension {M M' N : FrobeniusModuleCat (σ : R →+* R)}
    (c : N.carrier →ₗ[R] M.carrier) (u : M ⟶ M') :
    ∃ e : (cocycleExtensionShortComplex M N c).push u ≅
        cocycleExtensionShortComplex M' N (u.hom.f.hom.comp c),
      e.hom.τ₁ = 𝟙 M' ∧ e.hom.τ₃ = 𝟙 N := by
  let ψ := cocycleExtensionPushMap c u
  have hsq : cocycleExtensionInl M N c ≫ ψ = u ≫ cocycleExtensionInl M' N (u.hom.f.hom.comp c) := by
    apply hom_ext
    ext m
    simp only [comp_hom_f, cocycleExtensionInl_hom_f, ψ, cocycleExtensionPushMap,
      homMkOfFrobenius_hom_f, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    apply Prod.ext <;> simp
  let φ₂ : ((cocycleExtensionShortComplex M N c).push u).X₂ ⟶
      cocycleExtension M' N (u.hom.f.hom.comp c) :=
    Limits.pushout.desc ψ (cocycleExtensionInl M' N (u.hom.f.hom.comp c)) hsq
  have hτ₃ : φ₂ ≫ cocycleExtensionSnd M' N (u.hom.f.hom.comp c) =
      ((cocycleExtensionShortComplex M N c).push u).g ≫ 𝟙 N := by
    -- The last term of the pushout sequence is `N` only up to unfolding `push`.
    erw [Category.comp_id]
    apply Limits.pushout.hom_ext
    · calc
        Limits.pushout.inl _ _ ≫ φ₂ ≫ cocycleExtensionSnd M' N (u.hom.f.hom.comp c) =
            ψ ≫ cocycleExtensionSnd M' N (u.hom.f.hom.comp c) := by
          rw [Limits.pushout.inl_desc_assoc]
        _ = (cocycleExtensionShortComplex M N c).g := by
          apply hom_ext
          ext p
          simp [ψ, cocycleExtensionPushMap]
        _ = Limits.pushout.inl _ _ ≫ ((cocycleExtensionShortComplex M N c).push u).g := by
          rw [ShortComplex.push_g, Limits.pushout.inl_desc]
    · calc
        Limits.pushout.inr _ _ ≫ φ₂ ≫ cocycleExtensionSnd M' N (u.hom.f.hom.comp c) =
            cocycleExtensionInl M' N (u.hom.f.hom.comp c) ≫
              cocycleExtensionSnd M' N (u.hom.f.hom.comp c) := by
          rw [Limits.pushout.inr_desc_assoc]
        _ = 0 := (cocycleExtensionShortComplex M' N (u.hom.f.hom.comp c)).zero
        _ = Limits.pushout.inr _ _ ≫ ((cocycleExtensionShortComplex M N c).push u).g := by
          rw [ShortComplex.push_g, Limits.pushout.inr_desc]
  let φ : (cocycleExtensionShortComplex M N c).push u ⟶
      cocycleExtensionShortComplex M' N (u.hom.f.hom.comp c) :=
    ⟨𝟙 M', φ₂, 𝟙 N, by
      -- The first map of the pushed-out sequence is `pushout.inr`.
      change 𝟙 M' ≫ cocycleExtensionInl M' N (u.hom.f.hom.comp c) =
        ((cocycleExtensionShortComplex M N c).push u).f ≫ φ₂
      rw [Category.id_comp, ShortComplex.push_f]
      exact (Limits.pushout.inr_desc _ _ _).symm, hτ₃⟩
  have := isIso_of_shortExact_of_isIso₁₃ φ ((cocycleExtensionShortComplex_shortExact M N c).push u)
    (cocycleExtensionShortComplex_shortExact M' N (u.hom.f.hom.comp c)) (IsIso.id _) (IsIso.id _)
  exact ⟨asIso φ, rfl, rfl⟩

private def cocycleExtensionPullMap {M N' N : FrobeniusModuleCat (σ : R →+* R)}
    (c : N.carrier →ₗ[R] M.carrier) (v : N' ⟶ N) :
    cocycleExtension M N' (c.comp v.hom.f.hom) ⟶ cocycleExtension M N c :=
  homMkOfFrobenius (ModuleCat.ofHom
    ((LinearMap.fst R M.carrier N'.carrier).prod
      (v.hom.f.hom.comp (LinearMap.snd R M.carrier N'.carrier)))) fun p ↦ by
    rcases p with ⟨m, n'⟩
    -- Evaluate the product map componentwise on the carrier `M × N'`.
    change (((cocycleExtension M N' (c.comp v.hom.f.hom)).frobenius (m, n')).1,
        v.hom.f ((cocycleExtension M N' (c.comp v.hom.f.hom)).frobenius (m, n')).2) =
      (cocycleExtension M N c).frobenius (m, v.hom.f n')
    rw [cocycleExtension_frobenius, cocycleExtension_frobenius]
    apply Prod.ext
    · simp only [LinearMap.comp_apply, map_frobenius v]
    · exact map_frobenius v n'

/-- The pullback of `cocycleExtensionShortComplex M N c` along `v : N' ⟶ N` is isomorphic (fixing
endpoints) to `cocycleExtensionShortComplex M N' (c ∘ v)`. -/
theorem exists_iso_pull_cocycleExtension {M N' N : FrobeniusModuleCat (σ : R →+* R)}
    (c : N.carrier →ₗ[R] M.carrier) (v : N' ⟶ N) :
    ∃ e : (cocycleExtensionShortComplex M N c).pull v ≅
        cocycleExtensionShortComplex M N' (c.comp v.hom.f.hom),
      e.hom.τ₁ = 𝟙 M ∧ e.hom.τ₃ = 𝟙 N' := by
  let ψ := cocycleExtensionPullMap c v
  have hsq : cocycleExtensionSnd M N' (c.comp v.hom.f.hom) ≫ v =
      ψ ≫ (cocycleExtensionShortComplex M N c).g := by
    apply hom_ext
    ext p
    simp [ψ, cocycleExtensionPullMap]
  let φ₂ : cocycleExtension M N' (c.comp v.hom.f.hom) ⟶
      ((cocycleExtensionShortComplex M N c).pull v).X₂ :=
    Limits.pullback.lift (cocycleExtensionSnd M N' (c.comp v.hom.f.hom)) ψ hsq
  have hτ₁ : 𝟙 M ≫ ((cocycleExtensionShortComplex M N c).pull v).f =
      (cocycleExtensionShortComplex M N' (c.comp v.hom.f.hom)).f ≫ φ₂ := by
    apply Limits.pullback.hom_ext
    · rw [Category.id_comp, ShortComplex.pull_f, Limits.pullback.lift_fst, Category.assoc,
        Limits.pullback.lift_fst]
      apply hom_ext
      ext m
      simp
    · rw [Category.id_comp, ShortComplex.pull_f, Limits.pullback.lift_snd, Category.assoc,
        Limits.pullback.lift_snd]
      apply hom_ext
      ext m
      simp [ψ, cocycleExtensionPullMap]
  let φ : cocycleExtensionShortComplex M N' (c.comp v.hom.f.hom) ⟶
      (cocycleExtensionShortComplex M N c).pull v :=
    ⟨𝟙 M, φ₂, 𝟙 N', hτ₁, by
      rw [ShortComplex.pull_g, Category.comp_id]
      exact Limits.pullback.lift_fst _ _ _⟩
  have := isIso_of_shortExact_of_isIso₁₃ φ
    (cocycleExtensionShortComplex_shortExact M N' (c.comp v.hom.f.hom))
    ((cocycleExtensionShortComplex_shortExact M N c).pull v) (IsIso.id _) (IsIso.id _)
  refine ⟨(asIso φ).symm, ?_, ?_⟩
  · have h1 := congrArg ShortComplex.Hom.τ₁ (asIso φ).inv_hom_id
    -- `(asIso φ).hom.τ₁` is the identity of `M` by construction of `φ`.
    change (asIso φ).symm.hom.τ₁ ≫ 𝟙 M = 𝟙 M at h1
    simpa only [Category.comp_id] using h1
  · have h3 := congrArg ShortComplex.Hom.τ₃ (asIso φ).inv_hom_id
    -- `(asIso φ).hom.τ₃` is the identity of `N'` by construction of `φ`.
    change (asIso φ).symm.hom.τ₃ ≫ 𝟙 N' = 𝟙 N' at h3
    simpa only [Category.comp_id] using h3

end Classification

end TauCeti.FrobeniusModuleCat
