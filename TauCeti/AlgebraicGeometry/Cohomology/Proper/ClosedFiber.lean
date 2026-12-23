/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.Cohomology.ClosedCover
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.ScalarQuotient
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSectionsSmul
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Ampleness is detected on the closed fibre

Let `X` be proper over a Noetherian ring `R`, let `I` be an ideal contained in the Jacobson radical
of `R`, for instance the maximal ideal of a Noetherian local ring, and let `X₀ = X ×_R R/I`.
A line bundle `L` on `X` is ample if and only if its restriction to `X₀` is ample
(`AlgebraicGeometry.Scheme.Hom.isAmple_pullback_iff_of_le_jacobson`). No flatness is
assumed, and `R` need not be complete.

The proof is a dévissage. For a coherent sheaf `F` on `X`, consider the ideals `J` of `R` which
annihilate `F`. If `I ≤ J`, then `F` is the direct image of a coherent sheaf on `X₀`, and Serre
vanishing on `X₀` kills the higher cohomology of `L^{⊗n} ⊗ F` for large `n`. Otherwise choose
`t ∈ I` outside `J`. By Noetherian induction on `J` the statement holds for `F / tF`. The kernel and
the image of multiplication by `t` on `F` give two short exact sequences, from which multiplication
by `t` on `H^q(X, L^{⊗n} ⊗ F)` is surjective as soon as `H^{q+1}(X, L^{⊗n} ⊗ ker t)` and
`H^q(X, L^{⊗n} ⊗ F/tF)` vanish. The cohomology is finite over `R` because `X` is proper, so it
vanishes by Nakayama's lemma; the required vanishing in degree `q + 1` comes from descending
induction on `q`. Applied to ideal sheaves, this gives the vanishing in the cohomological criterion
`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_mk_of_subsingleton_cohomology_one`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.eventually_subsingleton_cohomology_tensorPow_tensor_of_le_jacobson`:
  Serre vanishing for a line bundle which is ample on `X ×_R R/I`.
* `AlgebraicGeometry.Scheme.Hom.isAmple_pullback_iff_of_le_jacobson`: ampleness on `X` and on
  `X ×_R R/I` are equivalent.

## References

* A. Grothendieck, *EGA III₁*, 4.7.1. The case of the maximal ideal of a Noetherian local ring is
  the local step of its proof that ampleness on the fibres is an open condition.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Proposition III.5.3, for the cohomological criterion of ampleness.
-/

public section

open CategoryTheory Filter Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- If multiplication by `t` on `F` has kernel without cohomology in degree `q + 1` and cokernel
without cohomology in degree `q`, both after tensoring with a vector bundle `E`, and `t` lies in the
Jacobson radical, then `H^q(E ⊗ F)` vanishes when it is a finite module, by Nakayama's lemma. -/
private theorem subsingleton_cohomology_tensor_of_kernel_of_cokernel (E F : X.Modules)
    [E.IsLocallyFree] [E.IsFiniteType] {t : R} (ht : t ∈ Ring.jacobson R) (q : ℕ)
    [Module.Finite R (Cohomology (E ⊗ F) q)]
    (hK : Subsingleton (Cohomology
      (E ⊗ kernel (F.globalSectionsSmul (baseRingToGlobalSections R X t))) (q + 1)))
    (hC : Subsingleton (Cohomology
      (E ⊗ cokernel (F.globalSectionsSmul (baseRingToGlobalSections R X t))) q)) :
    Subsingleton (Cohomology (E ⊗ F) q) := by
  set T := F.globalSectionsSmul (baseRingToGlobalSections R X t)
  have h₁ := Scheme.Modules.shortExact_map_tensorLeft E
    (ShortComplex.exact_kernel T).shortExact_factorThruImage
  have h₂ := Scheme.Modules.shortExact_map_tensorLeft E
    (ShortComplex.shortExact_image_ι_cokernel_π T)
  -- Multiplication by `t` on `H^q(E ⊗ F)` factors through two surjections.
  have hs₁ : Function.Surjective (cohomologyMap (E ◁ factorThruImage T) q) :=
    cohomologyMap_surjective h₁ q (q + 1) rfl hK
  have hs₂ : Function.Surjective (cohomologyMap (E ◁ image.ι T) q) := fun y ↦
    (exact_cohomologyMap_cohomologyMap h₂ q y).mp (hC.elim _ _)
  have hsmul (y : Cohomology (E ⊗ F) q) : ∃ x, t • x = y := by
    obtain ⟨z, rfl⟩ := hs₂ y
    obtain ⟨x, rfl⟩ := hs₁ z
    refine ⟨x, ?_⟩
    rw [base_smul_cohomology, ← cohomologyMap_globalSectionsSmul_apply,
      ← whiskerLeft_globalSectionsSmul]
    have hT : E ◁ T = E ◁ factorThruImage T ≫ E ◁ image.ι T := by
      rw [← whiskerLeft_comp, image.fac]
    have h := ConcreteCategory.congr_hom ((cohomologyFunctor X q).map_comp
      (E ◁ factorThruImage T) (E ◁ image.ι T)) x
    simp only [← hT, cohomologyFunctor_map] at h
    exact h
  refine (Submodule.subsingleton_iff R).mp <| subsingleton_of_bot_eq_top <| Eq.symm <|
    Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {t}) ⊤ Module.Finite.fg_top
      (fun y _ ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  obtain ⟨x, rfl⟩ := hsmul y
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t) Submodule.mem_top

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X X₀ : Scheme.{u}}
  (f : X ⟶ Spec (.of R)) [IsProper f] {I : Ideal R} {i : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of (R ⧸ I))}

/-- A coherent sheaf annihilated by `I` is the direct image of a coherent sheaf on `X ×_R R/I`, so
its twists by a line bundle ample there have no higher cohomology. -/
private theorem eventually_subsingleton_cohomology_of_forall_globalSectionsSmul_eq_zero
    [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (H : IsPullback i f₀ (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))
    (L : InvertibleSheaf X) (hL : (LineBundleClass.pullback i (LineBundleClass.mk L)).IsAmple)
    (F : X.Modules) [F.IsFinitePresentation]
    (hF : ∀ r ∈ I, F.globalSectionsSmul (baseRingToGlobalSections R X r) = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ q > 0, Subsingleton (Cohomology (TauCeti.tensorPow L.obj n ⊗ F) q) := by
  have hq : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion i := MorphismProperty.of_isPullback H.flip hq
  -- The ideal sheaf of `i` is generated by the functions of `I`, which annihilate `F`.
  have hker (U : X.affineOpens) : i.ker.ideal U ≤ Module.annihilator Γ(X, U) Γ(F, U) := by
    rw [IdealSheafData.ker_eq_comap_of_isPullback _ H, Scheme.Hom.ker_Spec_map,
      IdealSheafData.ideal_comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom, Ideal.mk_ker,
      Ideal.map_le_iff_le_comap]
    intro r hr
    refine Module.mem_annihilator.mpr fun s ↦ ?_
    have h := congrArg (fun φ ↦ φ.app U.val s) (hF r hr)
    rw [globalSectionsSmul_app, smul_apply, baseRingToGlobalSections_apply] at h
    exact h
  have := isIso_unit_app_of_ker_ideal_le_annihilator i F hker
  let e : F ≅ (pushforward i).obj ((Scheme.Modules.pullback i).obj F) :=
    asIso ((pullbackPushforwardAdjunction i).unit.app F)
  let P : InvertibleSheaf X := ⟨𝟙_ X.Modules, inferInstance⟩
  filter_upwards [(X ↘ Spec (.of R)).eventually_subsingleton_cohomology_tensorPow_tensor_pushforward
    i ((Scheme.Modules.pullback i).obj F) L P hL] with n h q hq
  exact (subsingleton_cohomology_congr
    (whiskerRightIso (λ_ (TauCeti.tensorPow L.obj n)) _ ≪≫ whiskerLeftIso _ e.symm) q).mp (h q hq)

/-- **Serre vanishing for a line bundle ample on the closed fibre.** Let `X` be proper over a
Noetherian ring `R` and let `L` be a line bundle on `X` whose restriction to `X ×_R R/I` is ample,
for an ideal `I` contained in the Jacobson radical of `R`. For every quasi-coherent `F` of finite
type, `H^q(X, L^{⊗n} ⊗ F) = 0` for all `q > 0` and all sufficiently large `n`. -/
theorem eventually_subsingleton_cohomology_tensorPow_tensor_of_le_jacobson
    (hI : I ≤ Ring.jacobson R)
    (H : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))
    (L : InvertibleSheaf X) (hL : (LineBundleClass.pullback i (LineBundleClass.mk L)).IsAmple)
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∀ᶠ n : ℕ in atTop, ∀ q > 0, Subsingleton (Cohomology (TauCeti.tensorPow L.obj n ⊗ F) q) := by
  let _ : X.Over (Spec (.of R)) := ⟨f⟩
  have hf : IsProper (X ↘ Spec (.of R)) := ‹IsProper f›
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  obtain ⟨N, hN⟩ := exists_subsingleton_cohomology X
  let φ := baseRingToGlobalSections R X
  -- Noetherian induction on an ideal `J` annihilating `F`.
  suffices key : ∀ (J : Ideal R) (F : X.Modules) [F.IsFinitePresentation],
      J ≤ RingHom.ker (F.globalSectionsAction.comp φ) → ∀ᶠ n : ℕ in atTop, ∀ q > 0,
        Subsingleton (Cohomology (TauCeti.tensorPow L.obj n ⊗ F) q) by
    have := (isPseudoCoherent_of_isLocallyNoetherian F).isFinitePresentation
    exact key ⊥ F bot_le
  have hmem (F : X.Modules) (r : R) :
      r ∈ RingHom.ker (F.globalSectionsAction.comp φ) ↔ F.globalSectionsSmul (φ r) = 0 := by
    rw [RingHom.mem_ker, RingHom.comp_apply, globalSectionsAction_apply]
    exact ⟨fun h ↦ congrArg End.asHom h, fun h ↦ End.ext h⟩
  intro J
  induction J using WellFoundedGT.induction with
  | ind J ih =>
  by_cases hIJ : I ≤ J
  · exact fun F _ hF ↦ eventually_subsingleton_cohomology_of_forall_globalSectionsSmul_eq_zero H L
      hL F fun r hr ↦ (hmem F r).mp (hF (hIJ hr))
  obtain ⟨t, htI, htJ⟩ := not_le_iff_exists_mem_notMem.mp hIJ
  -- Descending induction on the degree, through the bound `N ≤ q + m`.
  suffices hm : ∀ (m : ℕ) (F : X.Modules) [F.IsFinitePresentation],
      J ≤ RingHom.ker (F.globalSectionsAction.comp φ) → ∀ᶠ n : ℕ in atTop, ∀ q > 0, N ≤ q + m →
        Subsingleton (Cohomology (TauCeti.tensorPow L.obj n ⊗ F) q) from
    fun F _ hF ↦ (hm N F hF).mono fun n h q hq ↦ h q hq (Nat.le_add_left N q)
  intro m
  induction m with
  | zero => exact fun F _ _ ↦ Eventually.of_forall fun n q _ hq ↦ hN _ q hq
  | succ m hm =>
  intro F _ hF
  let T := F.globalSectionsSmul (φ t)
  have hker : J ≤ RingHom.ker ((kernel T).globalSectionsAction.comp φ) := fun r hr ↦ by
    rw [hmem, ← cancel_mono (kernel.ι T), globalSectionsSmul_naturality, (hmem F r).mp (hF hr),
      comp_zero, zero_comp]
  have hcoker : J ⊔ Ideal.span {t} ≤ RingHom.ker ((cokernel T).globalSectionsAction.comp φ) := by
    refine sup_le (fun r hr ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · rw [hmem, ← cancel_epi (cokernel.π T), ← globalSectionsSmul_naturality,
        (hmem F r).mp (hF hr), comp_zero, zero_comp]
    · exact (hmem _ t).mpr (F.globalSectionsSmul_scalarQuotient_self (φ t))
  have hlt : J < J ⊔ Ideal.span {t} :=
    left_lt_sup.mpr fun h ↦ htJ ((Ideal.span_singleton_le_iff_mem _).mp h)
  filter_upwards [hm (kernel T) hker, ih _ hlt (cokernel T) hcoker] with n hK hC q hq hle
  have := finite_cohomology_of_isProper R (TauCeti.tensorPow L.obj n ⊗ F) q
  exact subsingleton_cohomology_tensor_of_kernel_of_cokernel _ F (hI htI) q
    (hK (q + 1) q.succ_pos (by omega)) (hC q hq)

/-- **Ampleness is detected on the closed fibre.** Let `X` be proper over a Noetherian ring `R` and
let `I` be an ideal contained in the Jacobson radical of `R`, for instance the maximal ideal of a
local ring. A line-bundle class on `X` is ample if and only if its pullback to `X ×_R R/I` is
ample. The scheme `X` need not be flat over `R`. -/
theorem isAmple_pullback_iff_of_le_jacobson (f : X ⟶ Spec (.of R)) [IsProper f] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) {i : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of (R ⧸ I))}
    (H : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))
    {a : LineBundleClass X} : (LineBundleClass.pullback i a).IsAmple ↔ a.IsAmple := by
  have hq : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion i := MorphismProperty.of_isPullback H.flip hq
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback i⟩
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  have : IsNoetherian X := isNoetherian_of_finiteType f
  refine LineBundleClass.isAmple_mk_of_subsingleton_cohomology_one L fun J ↦ ?_
  obtain ⟨n, hn, hn'⟩ := ((f.eventually_subsingleton_cohomology_tensorPow_tensor_of_le_jacobson hI
    H L h J.sheaf).and (eventually_gt_atTop 0)).exists
  exact ⟨n, hn', hn 1 one_pos⟩

end AlgebraicGeometry.Scheme.Hom
