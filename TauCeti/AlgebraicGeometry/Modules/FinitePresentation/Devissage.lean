/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Length
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.RingTheory.Length.Localization
import TauCeti.RingTheory.Length.Support
import TauCeti.RingTheory.SimpleModule.LocalRing
import TauCeti.Topology.Sober

/-!
# Dévissage of coherent sheaves on a Noetherian scheme

Let `X` be a Noetherian scheme and `P` a property of `𝒪_X`-modules. Suppose that `P` holds for
the zero module, that in every short exact sequence of coherent (that is, finitely presented)
modules `P` passes from any two terms to the third, and that for every irreducible closed subset
`Z ⊆ X` with generic point `ξ` some coherent module `G` with `P` has support `Z` and stalk of
length one at `ξ`, that is, `G_ξ ≅ κ(ξ)`. Then `P` holds for every coherent module
(`AlgebraicGeometry.Scheme.Modules.induction_on_isFinitePresentation`). This is the standard way
of reducing statements about all coherent sheaves to the sheaves `𝒪_Z` of integral closed
subschemes, or to any other convenient family of generically rank-one sheaves on them; it drives,
for instance, proofs of finiteness of cohomology and of GAGA-type comparisons.

The proof is a Noetherian induction on the support `{x | F_x ≠ 0}`, which is closed. If `ξ` is a
point of the support with no proper generalization in it, the stalk `F_ξ` has finite length
(`AlgebraicGeometry.Scheme.Modules.isFiniteLength_stalk_of_forall_specializes`), and an inner
induction on this length reduces it by one at each step: on an affine chart around `ξ` there is a
morphism from `F` to the given module `G` that is surjective at `ξ`, and extending it from the
chart produces a coherent `H` with morphisms `F ← H → G`, the first one an isomorphism at `ξ`. The
kernels and cokernels of these morphisms are supported on proper closed subsets of the support,
except for the kernel of `H → G`, whose stalk at `ξ` is shorter than `F_ξ`.

## References

* The Stacks Project, Lemma 30.12.6 (Tag 01YI), coherent sheaves on Noetherian schemes.
* The Stacks Project, Lemma 28.23.4 (Tag 01PI), extension of coherent sheaves and their
  morphisms from open subschemes.
* A. Grothendieck, *EGA III*, Théorème 3.1.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- On a locally Noetherian scheme, the stalk of a quasi-coherent module `F` of finite type at a
point `ξ` has finite length over the local ring `𝒪_{X,ξ}` when no other point of the support of
`F` specializes to `ξ`. If `F_ξ ≠ 0`, such a point is the generic point of an irreducible
component of the support, and the stalk there is the localization of a finite module at a
minimal prime of its support. -/
theorem isFiniteLength_stalk_of_forall_specializes [IsLocallyNoetherian X] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] {ξ : X}
    (hξ : ∀ y, Nontrivial (F.presheaf.stalk y) → y ⤳ ξ → y = ξ) :
    IsFiniteLength (X.presheaf.stalk ξ) (F.presheaf.stalk ξ) := by
  by_cases hF : Nontrivial (F.presheaf.stalk ξ)
  swap
  · have : Subsingleton (F.presheaf.stalk ξ) := not_nontrivial_iff_subsingleton.mp hF
    exact .of_subsingleton
  obtain ⟨U, hU, hξU, -⟩ := exists_isAffineOpen_mem_and_subset (show ξ ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨x, rfl⟩ : ∃ x : U, (x : X) = ξ := ⟨⟨ξ, hξU⟩, rfl⟩
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := F.finite_sections_of_isAffineOpen U hU
  let := X.presheaf.algebra_section_stalk x
  have := hU.isLocalization_stalk x
  have := F.isLocalizedModule_germₗ x hU
  rw [← Module.length_ne_top_iff, IsLocalizedModule.length_eq_length_localizedModule
    (hU.primeIdealOf x).asIdeal.primeCompl (F.germₗ x), Module.length_ne_top_iff]
  refine Module.isFiniteLength_localizedModule_of_mem_minimalPrimes ?_
  -- A prime `q` of `Γ(X, U)` corresponds to the point `hU.fromSpec q` of `U`, whose stalk is
  -- the localization of `Γ(F, U)` at `q`.
  have hpt : ∀ q : PrimeSpectrum Γ(X, U), ∃ y : U, hU.primeIdealOf y = q ∧
      (y : X) = hU.fromSpec q := by
    intro q
    have hq : hU.fromSpec q ∈ U := by
      rw [← SetLike.mem_coe, ← hU.range_fromSpec]
      exact ⟨q, rfl⟩
    refine ⟨⟨_, hq⟩, hU.fromSpec.isOpenEmbedding.injective ?_, rfl⟩
    rw [hU.fromSpec_primeIdealOf]
  have hsupp : ∀ q : PrimeSpectrum Γ(X, U), q ∈ Module.support Γ(X, U) Γ(F, U) →
      Nontrivial (F.presheaf.stalk (hU.fromSpec q)) := by
    intro q hq
    obtain ⟨y, hyq, hy⟩ := hpt q
    have := hU.isLocalization_stalk y
    have := F.isLocalizedModule_germₗ y hU
    rw [Module.mem_support_iff, ← hyq] at hq
    rw [← hy]
    exact (IsLocalizedModule.iso _ (F.germₗ y)).toEquiv.nontrivial_congr.mp hq
  have hp : hU.primeIdealOf x ∈ Module.support Γ(X, U) Γ(F, U) := by
    rw [Module.mem_support_iff]
    exact (IsLocalizedModule.iso _ (F.germₗ x)).toEquiv.nontrivial_congr.mpr hF
  -- The prime of `ξ` is minimal in the support, since `ξ` has no proper generalization there.
  refine ⟨⟨inferInstance, Module.mem_support_iff_of_finite.mp hp⟩, fun q ⟨hq, hIq⟩ hqp ↦ ?_⟩
  let Q : PrimeSpectrum Γ(X, U) := ⟨q, hq⟩
  have hQ : hU.fromSpec Q = hU.fromSpec (hU.primeIdealOf x) := by
    rw [hU.fromSpec_primeIdealOf]
    refine hξ _ (hsupp Q (Module.mem_support_iff_of_finite.mpr hIq)) ?_
    rw [← hU.fromSpec_primeIdealOf x]
    exact ((PrimeSpectrum.le_iff_specializes Q _).mp hqp).map hU.fromSpec.continuous
  exact (congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective hQ)).ge

/-- On the affine chart `Spec Γ(X, U) ⟶ X` of an affine open `U ∋ x`, a coherent module `F` with
`F_x ≠ 0` has a morphism to a quasi-coherent module `G` with simple stalk `G_x` that is nonzero
on the germ at `x` of some section of `F` over `U`. -/
private theorem exists_hom_restrict_fromSpec_germ_ne_zero (F G : X.Modules)
    [F.IsFinitePresentation] [G.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (x : U)
    [Nontrivial (F.presheaf.stalk x)]
    [IsSimpleModule (X.presheaf.stalk x) (G.presheaf.stalk x)] :
    ∃ (φ : F.restrict hU.fromSpec ⟶ G.restrict hU.fromSpec) (m : Γ(F, U)),
      G.presheaf.germ U x x.property ((G.fromSpecSectionsEquiv hU).symm
        (φ.app ⊤ (F.fromSpecSectionsEquiv hU m))) ≠ 0 := by
  let := X.presheaf.algebra_section_stalk x
  have := hU.isLocalization_stalk x
  have := F.isLocalizedModule_germₗ x hU
  have := G.isLocalizedModule_germₗ x hU
  have := F.finitePresentation_sections_of_isAffineOpen U hU
  have : Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    Module.Finite.of_isLocalizedModule (hU.primeIdealOf x).asIdeal.primeCompl (F.germₗ x)
  obtain ⟨ψ₀, hψ₀⟩ := TauCeti.IsLocalRing.exists_linearMap_ne_zero_of_isSimpleModule
    (R := X.presheaf.stalk x) (M := F.presheaf.stalk x) (N := G.presheaf.stalk x)
  obtain ⟨v, hv⟩ : ∃ v, ψ₀ v ≠ 0 := by
    by_contra! h
    exact hψ₀ (LinearMap.ext h)
  -- Elements of the localizing submonoid act injectively on `G_x`.
  have hunit (s : (hU.primeIdealOf x).asIdeal.primeCompl) (w : G.presheaf.stalk x)
      (hw : w ≠ 0) : s • w ≠ 0 := by
    have hs := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (G.germₗ x) s)
    exact fun h ↦ hw (hs.1 (by simpa [Submonoid.smul_def] using h))
  obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj (hU.primeIdealOf x).asIdeal.primeCompl
    (F.germₗ x) v
  let g : Γ(F, U) →ₗ[Γ(X, U)] G.presheaf.stalk x := (ψ₀.restrictScalars Γ(X, U)) ∘ₗ F.germₗ x
  have hgm : g m ≠ 0 := by
    simp only [g, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars, ← hms,
      LinearMap.map_smul_of_tower]
    exact hunit s _ hv
  -- Since `Γ(F, U)` is finitely presented, `g` lifts to sections after clearing a denominator.
  obtain ⟨h, t, hh⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    (hU.primeIdealOf x).asIdeal.primeCompl (G.germₗ x) g
  have hhm : G.germₗ x (h m) ≠ 0 := by
    rw [← LinearMap.comp_apply, hh, LinearMap.smul_apply]
    exact hunit t _ hgm
  -- On `Spec Γ(X, U)`, morphisms out of a quasi-coherent module are maps of global sections.
  let h₀ : Γ(F.restrict hU.fromSpec, ⊤) →ₗ[Γ(X, U)] Γ(G.restrict hU.fromSpec, ⊤) :=
    (G.fromSpecSectionsEquiv hU).toLinearMap ∘ₗ h ∘ₗ (F.fromSpecSectionsEquiv hU).symm.toLinearMap
  obtain ⟨φ, hφ⟩ := (moduleSpecΓFunctor_map_bijective (F.restrict hU.fromSpec)
    (G.restrict hU.fromSpec)).2
      (ModuleCat.ofHom (X := Γ(F.restrict hU.fromSpec, ⊤)) (Y := Γ(G.restrict hU.fromSpec, ⊤)) h₀)
  refine ⟨φ, m, ?_⟩
  have hφm : φ.app ⊤ (F.fromSpecSectionsEquiv hU m) = G.fromSpecSectionsEquiv hU (h m) := by
    refine (moduleSpecΓFunctor_map_apply φ (F.fromSpecSectionsEquiv hU m)).symm.trans ?_
    rw [hφ]
    -- The underlying map of `ModuleCat.ofHom h₀` is `h₀` by definition.
    change h₀ _ = _
    simp [h₀]
  rw [hφm, LinearEquiv.symm_apply_apply]
  rwa [germₗ_apply] at hhm

/-- The inductive step of dévissage. If `F_ξ ≠ 0` and `G_ξ` is simple, there are a coherent module
`H` supported in the union of the supports of `F` and `G` and morphisms `F ← H → G`, the first
bijective and the second surjective on stalks at `ξ`. -/
private theorem exists_roof [IsNoetherian X] (F G : X.Modules) [F.IsFinitePresentation]
    [G.IsFinitePresentation] (ξ : X) [Nontrivial (F.presheaf.stalk ξ)]
    [IsSimpleModule (X.presheaf.stalk ξ) (G.presheaf.stalk ξ)] :
    ∃ (H : X.Modules) (_ : H.IsFinitePresentation) (a : H ⟶ F) (b : H ⟶ G),
      Function.Bijective (a.stalkₗ ξ) ∧ Function.Surjective (b.stalkₗ ξ) ∧
        ∀ y, Nontrivial (H.presheaf.stalk y) →
          Nontrivial (F.presheaf.stalk y) ∨ Nontrivial (G.presheaf.stalk y) := by
  obtain ⟨U, hU, hξU, -⟩ := exists_isAffineOpen_mem_and_subset (show ξ ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨x, rfl⟩ : ∃ x : U, (x : X) = ξ := ⟨⟨ξ, hξU⟩, rfl⟩
  obtain ⟨φ, m, hm⟩ := exists_hom_restrict_fromSpec_germ_ne_zero F G hU x
  -- Extend `𝟙` and `φ` on the chart to morphisms `ψ₁ : G' ⟶ F` and `ψ₂ : G' ⟶ G` on `X`.
  obtain ⟨G', _, ψ₁, ψ₂, e, hψ₁, hψ₂⟩ :=
    exists_isFinitePresentation_restrictFunctor_map_eq_pair hU.fromSpec (𝟙 _) φ
  rw [Category.comp_id] at hψ₁
  let ψ : G' ⟶ F ⊞ G := biprod.lift ψ₁ ψ₂
  have hψ₁' : ψ ≫ biprod.fst = ψ₁ := biprod.lift_fst ψ₁ ψ₂
  have hψ₂' : ψ ≫ biprod.snd = ψ₂ := biprod.lift_snd ψ₁ ψ₂
  -- Replace `G'` by its image `H` in `F ⊞ G`.
  have : (image ψ).IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian (image ψ)).isFinitePresentation
  refine ⟨image ψ, inferInstance, image.ι ψ ≫ biprod.fst, image.ι ψ ≫ biprod.snd, ?_, ?_, ?_⟩
  · -- `ψ ≫ biprod.fst` is an isomorphism over `U`, and `G' ⟶ image ψ` is an epimorphism.
    have : IsIso ((restrictFunctor hU.fromSpec).map (ψ ≫ biprod.fst)) := by
      rw [hψ₁', hψ₁]
      infer_instance
    have hbij := (ψ ≫ biprod.fst).stalkₗ_bijective_of_isIso_restrictFunctor_map hU.fromSpec
      (by rw [hU.opensRange_fromSpec]; exact x.property)
    rw [← image.fac_assoc, Hom.stalkₗ_comp, LinearMap.coe_comp] at hbij
    have hq := (factorThruImage ψ).stalkₗ_surjective_of_epi (x : X)
    refine ⟨fun u v huv ↦ ?_, hbij.2.of_comp⟩
    obtain ⟨u, rfl⟩ := hq u
    obtain ⟨v, rfl⟩ := hq v
    exact congrArg _ (hbij.1 huv)
  · -- `ψ₂` is nonzero at `x`, so the map from `image ψ` to the simple module `G_x` is onto.
    have hne : ψ₂.stalkₗ x ≠ 0 := by
      intro h0
      apply hm
      let t : Γ(G', U) :=
        (G'.fromSpecSectionsEquiv hU).symm (e.inv.app ⊤ (F.fromSpecSectionsEquiv hU m))
      have h₁ := Hom.fromSpecSectionsEquiv_naturality G' ψ₂ hU t
      have he : e.hom.app ⊤ (e.inv.app ⊤ (F.fromSpecSectionsEquiv hU m)) =
          F.fromSpecSectionsEquiv hU m := by
        rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, e.inv_hom_id, Hom.id_app]
        rfl
      rw [hψ₂, Hom.comp_app, ConcreteCategory.comp_apply, LinearEquiv.apply_symm_apply, he] at h₁
      rw [h₁, LinearEquiv.symm_apply_apply, ← Hom.stalkₗ_germ, h0, LinearMap.zero_apply]
    rw [← hψ₂', ← image.fac_assoc, Hom.stalkₗ_comp] at hne
    rw [← LinearMap.range_eq_top]
    refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun h ↦ hne ?_
    rw [LinearMap.range_eq_bot.mp h, LinearMap.zero_comp]
  · intro y hy
    have := ((image.ι ψ).stalkₗ_injective_of_mono y).nontrivial
    by_contra! hFG
    have := hFG.1
    have := hFG.2
    have := subsingleton_stalk_biprod (M := F) (N := G) (y := y)
    exact false_of_nontrivial_of_subsingleton ((F ⊞ G).presheaf.stalk y)

/-- On a locally Noetherian scheme, a property of coherent modules satisfying two-out-of-three in
short exact sequences passes from the kernel, the cokernel and one end of a morphism to its
other end. -/
private theorem devissage_of_hom [IsLocallyNoetherian X] (P : X.Modules → Prop)
    (hexact : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsFinitePresentation → S.X₂.IsFinitePresentation → S.X₃.IsFinitePresentation →
        (P S.X₁ → P S.X₂ → P S.X₃) ∧ (P S.X₁ → P S.X₃ → P S.X₂) ∧
          (P S.X₂ → P S.X₃ → P S.X₁))
    {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation] (φ : M ⟶ N)
    (hK : P (kernel φ)) (hC : P (cokernel φ)) : (P M → P N) ∧ (P N → P M) := by
  have : (image φ).IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian (image φ)).isFinitePresentation
  have h₁ := hexact _ ((ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι φ) φ
    (kernel.condition φ)) (kernelIsKernel φ)).shortExact_factorThruImage) inferInstance
    inferInstance inferInstance
  have h₂ := hexact _ (ShortComplex.shortExact_image_ι_cokernel_π φ) inferInstance inferInstance
    inferInstance
  exact ⟨fun hM ↦ h₂.2.1 (h₁.1 hK hM) hC, fun hN ↦ h₁.2.1 hK (h₂.2.2 hN hC)⟩

/-- The inner induction of dévissage. Let `ξ ∈ T` and let `G` be a coherent module with `P`,
supported in `T`, whose stalk at `ξ` has length one. Suppose that `P` holds for every coherent
module supported in `T` whose stalk at `ξ` vanishes, and for every coherent module supported in `T`
whose stalk at `ξ` has length less than `n`. Then `P` holds for every coherent module `M` supported
in `T` with `M_ξ ≠ 0` of length `n`. -/
private theorem devissage_step [IsNoetherian X] (P : X.Modules → Prop)
    (hexact : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsFinitePresentation → S.X₂.IsFinitePresentation → S.X₃.IsFinitePresentation →
        (P S.X₁ → P S.X₂ → P S.X₃) ∧ (P S.X₁ → P S.X₃ → P S.X₂) ∧
          (P S.X₂ → P S.X₃ → P S.X₁))
    {T : Set X} {ξ : X} (hξT : ξ ∈ T) (G : X.Modules) [G.IsFinitePresentation]
    (hGT : {x : X | Nontrivial (G.presheaf.stalk x)} ⊆ T)
    (hGlen : Module.length (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) = 1) (hPG : P G)
    (hsmall : ∀ (M : X.Modules) [M.IsFinitePresentation],
      {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T → ∀ {ξ : X}, ξ ∈ T →
        ¬ Nontrivial (M.presheaf.stalk ξ) → P M)
    {n : ℕ} (ihn : ∀ k < n, ∀ (M : X.Modules), M.IsFinitePresentation →
      {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T →
        Module.length (X.presheaf.stalk ξ) (M.presheaf.stalk ξ) = k → P M)
    (M : X.Modules) [M.IsFinitePresentation] [Nontrivial (M.presheaf.stalk ξ)]
    (hM : {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T)
    (hMn : Module.length (X.presheaf.stalk ξ) (M.presheaf.stalk ξ) = n) : P M := by
  have : IsSimpleModule (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) :=
    Module.length_eq_one_iff.mp hGlen
  obtain ⟨H, _, a, b, ha, hb, hH⟩ := exists_roof M G ξ
  have hHT : {y : X | Nontrivial (H.presheaf.stalk y)} ⊆ T := fun y hy ↦
    (hH y hy).elim (fun h ↦ hM h) fun h ↦ hGT h
  -- The kernel of `b` is shorter at `ξ`, and the cokernel of `b` vanishes at `ξ`.
  have hKb : P (kernel b) := by
    have hlen := Module.length_eq_add_of_exact _ _ ((kernel.ι b).stalkₗ_injective_of_mono ξ) hb
      (exact_stalkₗ_of_exact (ShortComplex.exact_of_f_is_kernel
        (ShortComplex.mk (kernel.ι b) b (kernel.condition b)) (kernelIsKernel b)) ξ)
    rw [(LinearEquiv.ofBijective _ ha).length_eq, hMn, hGlen] at hlen
    have hfin : Module.length (X.presheaf.stalk ξ) ((kernel b).presheaf.stalk ξ) ≠ ⊤ := by
      intro h
      rw [h, top_add] at hlen
      exact ENat.natCast_ne_top n hlen
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hk] at hlen
    have hkn : n = k + 1 := by exact_mod_cast hlen
    exact ihn k (by omega) (kernel b) inferInstance
      (fun y (hy : Nontrivial _) ↦ hHT ((kernel.ι b).stalkₗ_injective_of_mono y).nontrivial)
      hk.symm
  have hCb : P (cokernel b) := hsmall (cokernel b)
    (fun y (hy : Nontrivial _) ↦ hGT ((cokernel.π b).stalkₗ_surjective_of_epi y).nontrivial) hξT
    (not_nontrivial_iff_subsingleton.mpr (b.subsingleton_stalk_cokernel_of_surjective_stalkₗ hb))
  -- The kernel and cokernel of `a` vanish at `ξ`.
  have hKa : P (kernel a) := hsmall (kernel a)
    (fun y (hy : Nontrivial _) ↦ hHT ((kernel.ι a).stalkₗ_injective_of_mono y).nontrivial) hξT
    (not_nontrivial_iff_subsingleton.mpr (a.subsingleton_stalk_kernel_of_injective_stalkₗ ha.1))
  have hCa : P (cokernel a) := hsmall (cokernel a)
    (fun y (hy : Nontrivial _) ↦ hM ((cokernel.π a).stalkₗ_surjective_of_epi y).nontrivial) hξT
    (not_nontrivial_iff_subsingleton.mpr (a.subsingleton_stalk_cokernel_of_surjective_stalkₗ ha.2))
  exact (devissage_of_hom P hexact a hKa hCa).1 ((devissage_of_hom P hexact b hKb hCb).2 hPG)

/-- **Coherent dévissage.** Let `X` be a Noetherian scheme and `P` a property of `𝒪_X`-modules
such that `P` holds for the zero module, `P` passes from any two terms of a short exact sequence
of finitely presented (coherent) modules to the third, and for every irreducible closed subset
`Z ⊆ X` with generic point `ξ` there is a coherent module `G` with `P` whose support
`{x | G_x ≠ 0}` is `Z` and whose stalk at `ξ` has length one, so that `G_ξ` is the residue field
`κ(ξ)`. Then `P` holds for every coherent module on `X`. -/
theorem induction_on_isFinitePresentation [IsNoetherian X] (P : X.Modules → Prop)
    (hzero : ∀ F : X.Modules, IsZero F → P F)
    (hexact : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsFinitePresentation → S.X₂.IsFinitePresentation → S.X₃.IsFinitePresentation →
        (P S.X₁ → P S.X₂ → P S.X₃) ∧ (P S.X₁ → P S.X₃ → P S.X₂) ∧
          (P S.X₂ → P S.X₃ → P S.X₁))
    (hgeneric : ∀ (Z : Set X) (ξ : X), IsClosed Z → IsIrreducible Z → IsGenericPoint ξ Z →
      ∃ G : X.Modules, G.IsFinitePresentation ∧
        {x : X | Nontrivial (G.presheaf.stalk x)} = Z ∧
        Module.length (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) = 1 ∧ P G)
    (F : X.Modules) [F.IsFinitePresentation] : P F := by
  -- Noetherian induction on a closed set `T` containing the support.
  suffices H : ∀ (T : Closeds X) (M : X.Modules), M.IsFinitePresentation →
      {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T → P M from
    H ⊤ F inferInstance (by simp)
  intro T
  induction T using WellFoundedLT.induction with | _ T ih => ?_
  -- Modules supported in `T` whose stalk at some point of `T` vanishes satisfy `P` by induction.
  have hsmall (M : X.Modules) [M.IsFinitePresentation]
      (hM : {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T) {ξ : X} (hξT : ξ ∈ T)
      (hξ : ¬ Nontrivial (M.presheaf.stalk ξ)) : P M :=
    ih ⟨_, M.isClosed_setOf_nontrivial_stalk fun U ↦ M.finite_sections_of_isAffineOpen U U.property⟩
      (lt_of_le_of_ne hM fun h ↦ hξ (by rw [← SetLike.mem_coe, ← h] at hξT; exact hξT))
      M inferInstance le_rfl
  rcases (T : Set X).eq_empty_or_nonempty with hT | ⟨x₀, hx₀⟩
  · intro M _ hM
    refine hzero M ((isZero_iff_forall_subsingleton_stalk M).mpr fun x ↦ ?_)
    by_contra h
    simpa [hT] using hM (not_subsingleton_iff_nontrivial.mp h)
  -- A point `ξ ∈ T` with no proper generalization in `T`, and the module `G` it is given.
  obtain ⟨ξ, hξT, -, hmax⟩ := T.isClosed.exists_maximal_specializes hx₀
  obtain ⟨G, _, hGsupp, hGlen, hPG⟩ :=
    hgeneric (closure {ξ}) ξ isClosed_closure isIrreducible_singleton.closure isGenericPoint_closure
  have hGT : {x : X | Nontrivial (G.presheaf.stalk x)} ⊆ T :=
    hGsupp ▸ T.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hξT)
  -- Inner induction on the length of the stalk at `ξ`, which is finite.
  suffices H : ∀ (n : ℕ) (M : X.Modules), M.IsFinitePresentation →
      {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T →
        Module.length (X.presheaf.stalk ξ) (M.presheaf.stalk ξ) = n → P M by
    intro M _ hM
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top_iff.mpr
      (isFiniteLength_stalk_of_forall_specializes M fun y hy hyξ ↦ hmax y (hM hy) hyξ))
    exact H n M inferInstance hM hn.symm
  intro n
  induction n using Nat.strong_induction_on with | _ n ihn => ?_
  intro M _ hM hMn
  by_cases hMξ : Nontrivial (M.presheaf.stalk ξ)
  · exact devissage_step P hexact hξT G hGT hGlen hPG hsmall ihn M hM hMn
  · exact hsmall M hM hξT hMξ

end AlgebraicGeometry.Scheme.Modules
