/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact
public import TauCeti.RingTheory.Flat.Balanced.Basic
import TauCeti.Algebra.Module.SnakeLemma
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Cyclic
import TauCeti.RingTheory.Flat.Balanced.Closure
import TauCeti.RingTheory.Flat.Balanced.Dimension
import TauCeti.RingTheory.Flat.Balanced.Projective

/-!
# Dimension shifting for `Tor` over a ring

Let `0 → N₁ → N₂ → N₃ → 0` be a short exact sequence of left modules over a ring `A` and `M` a
right `A`-module. If `Tor_{n+1}^A(M, N₂)` vanishes and `Tor_n^A(M, N₁ → N₂)` is zero, then the
connecting map of the long exact sequence of `Tor` in the left module identifies the underlying
abelian groups of `Tor_{n+1}^A(M, N₃)` and `Tor_n^A(M, N₁)`
(`CategoryTheory.ShortComplex.ShortExact.balancedTorSuccIso`, whose underlying map is described by
`CategoryTheory.ShortComplex.ShortExact.balancedTorSuccIso_hom`). When `N₂` is projective, both
hypotheses hold in every degree `n ≥ 1`, so `Tor` can be computed one step at a time along a
periodic resolution, as over the dual numbers `k[ε] = k[x] ⧸ (x²)`.

Two consequences of the long exact sequence only involve the vanishing of terms. If
`Tor_{n+1}^A(M, N₂)` and `Tor_n^A(M, N₁)` vanish, then so does `Tor_{n+1}^A(M, N₃)`
(`CategoryTheory.ShortComplex.ShortExact.isZero_balancedTor_succ_X₃`). If `Tor_n^A(M, N₁)`
vanishes, and `Tor_{n-1}^A(M, N₁)` as well if `n > 0`, then `N₂ → N₃` induces an isomorphism on
`Tor_n^A(M, -)`
(`CategoryTheory.ShortComplex.ShortExact.isIso_balancedTor_map_g`).

The last section shifts dimensions along a natural transformation `ε : F ⟶ 𝟭`, for an exact
endofunctor `F` of the category of left modules. If `F` sends projective modules to flat modules,
and `ε` is on projective modules surjective and injective modulo a left ideal `I`, then all maps
`ε : F(M) → M` induce isomorphisms on `Tor_n^A(K, -)` for the right modules `K` which are killed by
`I` (`TauCeti.isIso_balancedTor_map_app`). An example is the augmentation of the Singer construction
over the Steenrod algebra, with its augmentation ideal `I`.

The connecting map is the one of the corresponding long exact sequence for modules over a
preadditive category (`CategoryTheory.ShortComplex.ShortExact.torConnectingObj`, an isomorphism by
`CategoryTheory.ShortComplex.ShortExact.isIso_torConnectingObj`), transported along the
comparison `TauCeti.balancedTorForgetIso` of `BalancedTor` with `TauCeti.ModCat.tor` over
`SingleObj Aᵐᵒᵖ`, which identifies the underlying abelian groups.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460, Section 2, where the statement of the last section is
  proved for the Singer construction by applying it to a free resolution.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u t

namespace CategoryTheory.ShortComplex.ShortExact

open TauCeti

variable {R : Type t} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [Small.{v} A]
  {S : ShortComplex (ModuleCat.{v} A)}

/-- Under the hypotheses of `balancedTorSuccIso`, the connecting map of `Tor` for the image of `S`
in modules over `SingleObj Aᵐᵒᵖ` is an isomorphism. -/
private theorem isIso_torConnectingObj_map (hS : S.ShortExact) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ)
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (hf : ((BalancedTor R A n).obj M).map S.f = 0) :
    IsIso ((hS.map_of_exact (moduleCatEquivModCat.{v} A).functor).torConnectingObj
      ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) n) := by
  let V := (moduleCatEquivModCat.{v} A).functor
  let G := (moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M
  have h₂' : IsZero (((ModCat.tor (n + 1)).obj G).obj (V.obj S.X₂)) :=
    (isZero_balancedTor_obj_obj_iff R A (n + 1) M S.X₂).1 h₂
  -- The comparison is natural in the left module, so it carries `hf` to `ModCat.tor`.
  have hf' : ((ModCat.tor n).obj G).map (V.map S.f) = 0 := by
    refine (NatIso.naturality_1 ((balancedTorForgetIso R A n).app M) S.f).symm.trans ?_
    simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map, hf,
      Functor.map_zero, zero_comp, comp_zero]
  exact (hS.map_of_exact V).isIso_torConnectingObj G n h₂' hf'

/-- **Dimension shifting for `Tor` over a ring.** For a short exact sequence `S` of left modules,
if `Tor_{n+1}^A(M, S.X₂)` vanishes and `Tor_n^A(M, S.f)` is zero, then the connecting map of the
long exact sequence of `Tor` in the left module is an isomorphism of the underlying abelian groups
of `Tor_{n+1}^A(M, S.X₃)` and `Tor_n^A(M, S.X₁)`. The connecting map is the one for modules over
`SingleObj Aᵐᵒᵖ`, read through the comparison `TauCeti.balancedTorForgetIso`
(`CategoryTheory.ShortComplex.ShortExact.balancedTorSuccIso_hom`). -/
def balancedTorSuccIso (hS : S.ShortExact) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ)
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (hf : ((BalancedTor R A n).obj M).map S.f = 0) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj (((BalancedTor R A (n + 1)).obj M).obj S.X₃) ≅
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj (((BalancedTor R A n).obj M).obj S.X₁) :=
  haveI := isIso_torConnectingObj_map hS M n h₂ hf
  ((balancedTorForgetIso R A (n + 1)).app M).app S.X₃ ≪≫
    asIso ((hS.map_of_exact (moduleCatEquivModCat.{v} A).functor).torConnectingObj
      ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) n) ≪≫
    (((balancedTorForgetIso R A n).app M).app S.X₁).symm

/-- The isomorphism `balancedTorSuccIso` is the connecting map of `Tor` over `SingleObj Aᵐᵒᵖ`,
conjugated by the comparisons `TauCeti.balancedTorForgetIso` in degrees `n + 1` and `n`. -/
theorem balancedTorSuccIso_hom (hS : S.ShortExact) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ)
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (hf : ((BalancedTor R A n).obj M).map S.f = 0) :
    (hS.balancedTorSuccIso M n h₂ hf).hom =
      ((balancedTorForgetIso R A (n + 1)).hom.app M).app S.X₃ ≫
        (hS.map_of_exact (moduleCatEquivModCat.{v} A).functor).torConnectingObj
          ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) n ≫
        ((balancedTorForgetIso R A n).inv.app M).app S.X₁ :=
  (rfl)

/-- For a short exact sequence `S` of left modules, if `Tor_{n+1}^A(M, S.X₂)` and `Tor_n^A(M, S.X₁)`
vanish, then so does `Tor_{n+1}^A(M, S.X₃)`. -/
theorem isZero_balancedTor_succ_X₃ (hS : S.ShortExact) {M : ModuleCat.{v} Aᵐᵒᵖ} {n : ℕ}
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (h₁ : IsZero (((BalancedTor R A n).obj M).obj S.X₁)) :
    IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₃) := by
  have h := ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map_isZero h₁).of_iso
    (hS.balancedTorSuccIso M n h₂ (h₁.eq_of_src _ _))
  exact (IsZero.iff_id_eq_zero _).2 <|
    (forget₂ _ AddCommGrpCat.{v}).map_injective (h.eq_of_src _ _)

/-- Let `S` be a short exact sequence of left modules. If `Tor_k^A(M, S.X₁)` vanishes for `k = n`
and for `k = n - 1`, the latter only if `n > 0`, then `S.g` induces an isomorphism from
`Tor_n^A(M, S.X₂)` to `Tor_n^A(M, S.X₃)`. -/
theorem isIso_balancedTor_map_g (hS : S.ShortExact) {M : ModuleCat.{v} Aᵐᵒᵖ} {n : ℕ}
    (h : ∀ k ≤ n, n ≤ k + 1 → IsZero (((BalancedTor R A k).obj M).obj S.X₁)) :
    IsIso (((BalancedTor R A n).obj M).map S.g) := by
  let V := (moduleCatEquivModCat.{v} A).functor
  let G := (moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M
  have hE := (hS.map_of_exact V).tor_obj_exact G
  have h' (k : ℕ) (hk : k ≤ n) (hn : n ≤ k + 1) :
      IsZero (((ModCat.tor k).obj G).obj (V.obj S.X₁)) :=
    (isZero_balancedTor_obj_obj_iff R A k M S.X₁).1 (h k hk hn)
  cases n with
  | succ n =>
    rw [← isIso_iff_of_reflects_iso _ (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
    exact (NatIso.isIso_map_iff ((balancedTorForgetIso R A (n + 1)).app M) S.g).2
      ((hE n).isIso_map' 0 (by decide) ((h' (n + 1) (by lia) (by lia)).eq_of_src _ _)
        ((h' n (by lia) (by lia)).eq_of_tgt _ _))
  | zero =>
    -- In degree zero, `Tor` is the tensor product, which is right exact.
    have := hS.epi_g
    have : Epi (((BalancedTor R A 0).obj M).map S.g) := by
      have h := (asIso (fromBalancedTorZero.{v} R A)).app M
      rw [← NatIso.naturality_2 h S.g]
      infer_instance
    have : Mono ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map
        (((BalancedTor R A 0).obj M).map S.g)) := by
      have hg : Mono (((ModCat.tor 0).obj G).map (V.map S.g)) :=
        ((hE 0).exact 3).mono_g ((h' 0 le_rfl (by lia)).eq_of_src _ _)
      refine ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
        (((Functor.mapArrowFunctor _ _).mapIso ((balancedTorForgetIso R A 0).app M)).app
          (Arrow.mk S.g))).2 hg
    have := (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mono_of_mono_map this
    exact isIso_of_mono_of_epi _

end CategoryTheory.ShortComplex.ShortExact

namespace TauCeti

/-! ### Natural transformations to the identity functor -/

section NatTrans

variable {A : Type u} [Ring A] {F : ModuleCat.{v} A ⥤ ModuleCat.{v} A}

/-- Let `F` be an exact functor and `ε : F ⟶ 𝟭`. For a short exact sequence
`0 → M₁ → M₂ → M₃ → 0` such that `ε` is surjective on `M₁`, the kernel of `ε` on `M₂` maps onto the
kernel of `ε` on `M₃`. -/
private theorem map_ker_app_eq [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {ε : F ⟶ 𝟭 _} {S : ShortComplex (ModuleCat.{v} A)} (hS : S.ShortExact)
    (hε : Function.Surjective (ε.app S.X₁)) :
    (LinearMap.ker (ε.app S.X₂).hom).map (F.map S.g).hom = LinearMap.ker (ε.app S.X₃).hom := by
  have h {M N : ModuleCat.{v} A} (f : M ⟶ N) (v : F.obj M) :
      ε.app N (F.map f v) = f (ε.app M v) := ConcreteCategory.congr_hom (ε.naturality f) v
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hv ↦ ?_) fun v hv ↦ ?_
  · simp_all
  -- Correct a lift of `v` by an element of `F.obj S.X₁`.
  obtain ⟨(w : F.obj S.X₂), rfl⟩ := (hS.map_of_exact F).moduleCat_surjective_g v
  obtain ⟨x, hx⟩ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact
    (ε.app S.X₂ w) |>.1 ((h _ _).symm.trans hv)
  obtain ⟨y, rfl⟩ := hε x
  refine ⟨w - F.map S.f y, ?_, ?_⟩
  · simp [h, hx]
  · simpa using (S.map F).moduleCat_zero_apply y

variable (R : Type t) [CommRing R] [Algebra R A] [Small.{v} A]

/-- Let `F` be an exact functor, `ε : F ⟶ 𝟭`, and `N(M)` the kernel of `F(M) → M`. For a short exact
sequence `0 → M₁ → M₂ → M₃ → 0` such that `ε` is surjective on `M₁`, if `Tor_{n+1}^A(K, N(M₂))` and
`Tor_n^A(K, N(M₁))` vanish, then so does `Tor_{n+1}^A(K, N(M₃))`. -/
private theorem isZero_balancedTor_succ_ker_app [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {ε : F ⟶ 𝟭 _} {S : ShortComplex (ModuleCat.{v} A)}
    (hS : S.ShortExact) (hε : Function.Surjective (ε.app S.X₁)) {K : ModuleCat.{v} Aᵐᵒᵖ} {n : ℕ}
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj K).obj (.of A (LinearMap.ker (ε.app S.X₂).hom))))
    (h₁ : IsZero (((BalancedTor R A n).obj K).obj (.of A (LinearMap.ker (ε.app S.X₁).hom)))) :
    IsZero (((BalancedTor R A (n + 1)).obj K).obj (.of A (LinearMap.ker (ε.app S.X₃).hom))) := by
  have hF := hS.map_of_exact F
  have h {M N : ModuleCat.{v} A} (f : M ⟶ N) :
      f.hom ∘ₗ (ε.app M).hom = (ε.app N).hom ∘ₗ (F.map f).hom :=
    congrArg ModuleCat.Hom.hom (ε.naturality f).symm
  have hex := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    hF.exact).restrict_ker hS.moduleCat_injective_f (h S.f) (h S.g)
  refine (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero) hex
    (LinearMap.injective_restrict hF.moduleCat_injective_f
      fun _ ↦ LinearMap.map_mem_ker_of_comp_eq _ (h S.f))
    fun v ↦ ?_).isZero_balancedTor_succ_X₃ h₂ h₁
  obtain ⟨w, hw, hwv⟩ := (map_ker_app_eq hS hε).ge v.property
  exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩

/-- **`Tor`-equivalences from natural transformations.** Let `F` be an exact endofunctor of the
category of left `A`-modules with a natural transformation `ε : F ⟶ 𝟭`, and let `I` be a left ideal
of `A`. Suppose that, for every projective module `P`, the module `F(P)` is flat, the map
`ε : F(P) → P` is surjective, and its kernel is contained in `I • F(P)`. Then, for every module `M`
and every right module `K` which is killed by `I`, the map `ε : F(M) → M` induces an isomorphism
from `Tor_n^A(K, F(M))` to `Tor_n^A(K, M)` for all `n`. -/
theorem isIso_balancedTor_map_app [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (ε : F ⟶ 𝟭 _) {I : Ideal A} {K : ModuleCat.{v} Aᵐᵒᵖ}
    (hK : ∀ a ∈ I, ∀ x : K, MulOpposite.op a • x = 0)
    (hε : ∀ (P : ModuleCat.{v} A) [Module.Projective A P], Epi (ε.app P))
    (hF : ∀ (P : ModuleCat.{v} A) [Module.Projective A P], Module.BalancedFlat A (F.obj P))
    (hI : ∀ (P : ModuleCat.{v} A) [Module.Projective A P], LinearMap.ker (ε.app P).hom ≤ I • ⊤)
    (M : ModuleCat.{v} A) (n : ℕ) : IsIso (((BalancedTor R A n).obj K).map (ε.app M)) := by
  have (M : ModuleCat.{v} A) : Module.Projective A ↑(Projective.over M) :=
    (IsProjective.iff_projective _).2 (Projective.projective_over M)
  -- Every module is a quotient of a projective module, so that `ε` is surjective on all modules.
  replace hε (M : ModuleCat.{v} A) : Function.Surjective (ε.app M) := by
    have := hε (Projective.over M)
    have : Epi (F.map (Projective.π M) ≫ ε.app M) := by
      rw [ε.naturality]
      exact epi_comp _ _
    exact (ModuleCat.epi_iff_surjective _).1 (epi_of_epi (F.map (Projective.π M)) _)
  -- By the long exact sequence, it suffices that `Tor` vanishes on the kernels of `ε`.
  suffices h : ∀ n (M : ModuleCat.{v} A),
      IsZero (((BalancedTor R A n).obj K).obj (.of A (LinearMap.ker (ε.app M).hom))) from
    (LinearMap.shortExact_shortComplexKer (hε M)).isIso_balancedTor_map_g fun k _ _ ↦ h k M
  intro n
  induction n with
  | zero =>
    intro M
    refine IsZero.of_iso ?_ (((asIso (fromBalancedTorZero.{v} R A)).app K).app _)
    rw [BalancedTensorProduct.functor_obj_obj, ModuleCat.isZero_iff_subsingleton]
    let := BalancedTensorProduct.moduleRight R K
    let := BalancedTensorProduct.moduleLeft R (.of A (LinearMap.ker (ε.app M).hom))
    refine BalancedTensorProduct.subsingleton_of_smul_top_eq_top R hK ?_
    refine Submodule.map_injective_of_injective (LinearMap.ker (ε.app M).hom).injective_subtype ?_
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
    -- The kernel of `ε` on `M` is a quotient of its kernel on a projective module over `M`.
    exact LinearMap.smul_ker_eq_of_map_ker_eq (hε (Projective.over M)) (hI _)
      (map_ker_app_eq (Projective.kernelShortComplex_shortExact M) (hε _))
  | succ n ih =>
    intro M
    have := hF (Projective.over M)
    have : Module.BalancedFlat A
        (ModuleCat.of A (LinearMap.ker (ε.app (Projective.over M)).hom)) :=
      (Module.balancedFlat_iff_of_exact (Submodule.injective_subtype _)
        (hε (Projective.over M)) (LinearMap.exact_subtype_ker_map _)).1 ‹_›
    exact isZero_balancedTor_succ_ker_app R (Projective.kernelShortComplex_shortExact M) (hε _)
      (HasFlatDimensionLT.isZero_balancedTor R (n := 1) (Nat.le_add_left 1 n) K) (ih _)

end NatTrans

end TauCeti
