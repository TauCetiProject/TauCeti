/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Basic
public import TauCeti.RingTheory.Regular.Tor
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ModuleCat.Tensor.Basic

/-!
# Bocksteins of cross products and the Künneth sequence

Let `K` and `L` be chain complexes of modules over a commutative ring `R` for which the Künneth
sequence `HomologicalComplex.homologyKunnethShortComplex` is defined, and let `r` be regular on `R`.
The map `HomologicalComplex.homologyToTor` of that sequence, from `Hₘ₊₁(K ⊗ L)` to
`⨁_{p + q = m} Tor₁(Hₚ(K), H_q(L))`, is computed here on the classes that Bockstein homomorphisms
produce from cross products.

Let `a` and `b` be chains of `K` and `L` of degrees `p + 1` and `q + 1`, and `a'` and `b'` cycles
with `d a = r • a'` and `d b = r • b'`. Then

`ζ = a' ⊗ b + ε(p + 1) • a ⊗ b'`

is a cycle of `K ⊗ L` with `d (a ⊗ b) = r • ζ`, and `homologyToTor` sends its class to `ε(p)` times
Mac Lane's element `⟨[a'], r, [b']⟩` (`ModuleCat.torOneMk`) of the summand
`Tor₁(Hₚ(K), H_q(L))` (`HomologicalComplex.homologyToTor_homologyπ`). Here `ε` are the tensor signs,
so `ε(p) = (-1)^p` for complexes indexed by `ℕ`.  Indeed `homologyToTor` is determined by the
projection of `L` onto `L / Z(L)`, which kills the second term of `ζ` and sends the first one to
`[a'] × [b]`, and the presentation of `H_q(L)` by `H_{q+1}(L / Z(L)) ⟶ H_q(Z(L))` sends `[b]` to
`r • [b']`.

If `K'` and `L'` are the reductions of `K` and `L` modulo `r`, then `a` and `b` reduce to cycles,
whose classes `x` and `y` have Bocksteins `δ x = [a']` and `δ y = [b']`, and the class of `ζ` is the
Bockstein of `x × y`. This is `HomologicalComplex.exists_homologyToTor_eq_torOneMk_δ`, stated
for the Bockstein homomorphism of any complex `T` that receives a map from `K ⊗ L`; for singular
homology `T` is the singular chain complex of the product of two spaces.

## Main results

* `HomologicalComplex.homologyToTor_homologyπ`: the value of `homologyToTor` on the class of the
  cycle `ζ`.
* `HomologicalComplex.exists_homologyToTor_eq_torOneMk_δ`: the Bockstein of a cross product
  `x × y` comes from a class of `K ⊗ L` that `homologyToTor` sends to `⟨δ x, r, δ y⟩`, up to the
  sign `ε(p)`.

## References

* S. Mac Lane, *Homology*, Grundlehren der mathematischen Wissenschaften 114, Springer (1963),
  Chapter V, Sections 6 and 10 (torsion products and the Künneth formula).
* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math. 230
  (2022), Lemma 8.5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Submodule
open scoped TensorProduct

namespace HomologicalComplex

universe u

variable {R : Type u} [CommRing R] {I : Type*} [AddCancelCommMonoid I] [One I]

/-- `(p + 1) + q = (p + q) + 1` in an additive commutative monoid. -/
private lemma add_one_add_eq {p q m : I} (h : p + q = m) : p + 1 + q = m + 1 := by
  rw [add_right_comm, h]

/-- `p + (q + 1) = (p + q) + 1` in an additive monoid. -/
private lemma add_add_one_eq {p q m : I} (h : p + q = m) : p + (q + 1) = m + 1 := by
  rw [← add_assoc, h]

variable [(ComplexShape.down I).TensorSigns] [DecidableEq I]

section Chains

variable {K L : ChainComplex (ModuleCat.{u} R) I} [HasTensor K L]
  {r : R} {p q m : I} (h : p + q = m)
  {a : K.X (p + 1)} {a' : K.cycles p} (ha : K.d (p + 1) p a = r • K.iCycles p a')
  {b : L.X (q + 1)} {b' : L.cycles q} (hb : L.d (q + 1) q b = r • L.iCycles q b')

variable (a a' b b') in
/-- The chain `a' ⊗ b + ε(p + 1) • a ⊗ b'` of `K ⊗ L`. When `d a = r • a'` and `d b = r • b'`, it is
a cycle, and `r` times it is the boundary of `a ⊗ b`. -/
private abbrev bocksteinChain : (tensorObj K L).X (m + 1) :=
  ιTensorObj K L p (q + 1) (m + 1) (add_add_one_eq h) (K.iCycles p a' ⊗ₜ[R] b) +
    (ComplexShape.down I).ε (p + 1) •
      ιTensorObj K L (p + 1) q (m + 1) (add_one_add_eq h) (a ⊗ₜ[R] L.iCycles q b')

include ha hb in
/-- The chain `a' ⊗ b + ε(p + 1) • a ⊗ b'` is a cycle. -/
private lemma d_bocksteinChain : (tensorObj K L).d (m + 1) m (bocksteinChain h a a' b b') = 0 := by
  have hε : (ComplexShape.down I).ε p = -(ComplexShape.down I).ε (p + 1) :=
    ComplexShape.ε_succ _ (by simp)
  have h₁ := d_ιTensorObj_tmul_of_d_left_eq_zero K L (add_add_one_eq h) (q' := q) (by simp) h
    (K.moduleCat_d_iCycles_apply p _ a') b
  have h₂ := d_ιTensorObj_tmul_of_d_right_eq_zero K L (add_one_add_eq h) (p' := p) (by simp) h a
    (L.moduleCat_d_iCycles_apply q _ b')
  rw [bocksteinChain, map_add, map_zsmul_unit]
  refine (congrArg₂ (· + (ComplexShape.down I).ε (p + 1) • ·) h₁ h₂).trans ?_
  rw [ha, hb, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hε, Units.neg_smul,
    neg_add_cancel]

include ha hb in
/-- The boundary of `a ⊗ b` is `r • (a' ⊗ b + ε(p + 1) • a ⊗ b')`. -/
private lemma d_tmul_eq_smul_bocksteinChain :
    (tensorObj K L).d (m + 1 + 1) (m + 1) (ιTensorObj K L (p + 1) (q + 1) (m + 1 + 1)
      (add_add_one_eq (add_one_add_eq h)) (a ⊗ₜ[R] b)) = r • bocksteinChain h a a' b b' := by
  refine (d_ιTensorObj_tmul K L (add_add_one_eq (add_one_add_eq h)) (p' := p) (q' := q) (by simp)
    (by simp) (add_add_one_eq h) (add_one_add_eq h) a b).trans ?_
  rw [ha, hb, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_add, map_smul, map_smul,
    smul_comm r]

end Chains

variable [Small.{u} I]

/-- Representatives for the classes in the presentation of `H_q(L)` by the short exact sequence
`S`, which is applied to `0 ⟶ Z(L) ⟶ L ⟶ L / Z(L) ⟶ 0`. The middle term of that sequence is equal
to `L`, but not reducibly so, hence the equality `e`. -/
private lemma exists_presentation_lift {K L : ChainComplex (ModuleCat.{u} R) I}
    {S : ShortComplex (ChainComplex (ModuleCat.{u} R) I)} (hS : S.ShortExact) (e : S.X₂ = L)
    {r : R} {p q m : I} (h : p + q = m) (hg : cyclesMap S.g q = 0)
    (a : K.X (p + 1)) (a' : K.cycles p) (b : L.X (q + 1)) (b' : L.cycles q)
    (hb : L.d (q + 1) q b = r • L.iCycles q b') (z : (tensorObj K L).cycles (m + 1))
    (hz : (tensorObj K L).iCycles (m + 1) z = bocksteinChain h a a' b b') :
    ∃ (x₂ : S.X₁.homology q) (x₁ : S.X₃.homology (q + 1)),
      (homologyMap S.f q ≫ eqToHom (congrArg (·.homology q) e)) x₂ = L.homologyπ q b' ∧
        hS.δ (q + 1) q (by simp) x₁ = r • x₂ ∧
          (eqToHom (congrArg (fun M ↦ (tensorObj K M).homology (m + 1)) e.symm) ≫
            homologyMap (tensorLeftShortComplex K S).g (m + 1))
              ((tensorObj K L).homologyπ (m + 1) z) =
            homologyCross K S.X₃ p (q + 1) (m + 1) (add_add_one_eq h)
              (K.homologyπ p a' ⊗ₜ[R] x₁) := by
  subst e
  have hgb' : (S.g.f q).hom (S.X₂.iCycles q b') = 0 := by
    rw [← moduleCat_iCycles_cyclesMap_apply, hg]
    exact map_zero _
  -- `c` is the cycle `b'`, as an element of `S.X₁`, and `w` is the image of `b` in `S.X₃`.
  obtain ⟨c, hc⟩ := (hS.moduleCat_exact_f_f q _).mp hgb'
  have := hS.mono_f
  have hdc : S.X₁.d q ((ComplexShape.down I).next q) c = 0 :=
    d_apply_eq_zero_of_d_f_apply_eq_zero S.f <| by
      rw [hc]
      exact S.X₂.moduleCat_d_iCycles_apply q _ b'
  have hdw : S.X₃.d (q + 1) q (S.g.f (q + 1) b) = 0 := by
    refine (Hom.comm_apply S.g (q + 1) q b).trans ?_
    refine (congrArg _ hb).trans ?_
    rw [map_smul]
    exact (congrArg (r • ·) hgb').trans (smul_zero r)
  let c₀ := S.X₁.moduleCatCyclesMk c _ rfl hdc
  let w := S.X₃.moduleCatCyclesMk (S.g.f (q + 1) b) q
    ((ComplexShape.down I).next_eq' (by simp)) hdw
  have hc₀ : S.X₁.iCycles q c₀ = c := iCycles_moduleCatCyclesMk ..
  have hw : S.X₃.iCycles (q + 1) w = S.g.f (q + 1) b := iCycles_moduleCatCyclesMk ..
  refine ⟨S.X₁.homologyπ q c₀, S.X₃.homologyπ (q + 1) w, ?_, ?_, ?_⟩
  · rw [eqToHom_refl, Category.comp_id, moduleCat_homologyMap_homologyπ]
    congr 1
    refine S.X₂.moduleCat_iCycles_injective q ?_
    rw [moduleCat_iCycles_cyclesMap_apply, hc₀]
    exact hc
  · rw [← map_smul]
    refine hS.moduleCat_δ_homologyπ (q + 1) q _ w b hw.symm (r • c₀) ?_
    rw [map_smul, map_smul]
    exact (congrArg (r • ·) ((congrArg _ hc₀).trans hc)).trans hb.symm
  · rw [eqToHom_refl, Category.id_comp, moduleCat_homologyMap_homologyπ,
      moduleCat_homologyCross_tmul]
    congr 1
    refine moduleCat_iCycles_injective _ _ ?_
    rw [moduleCat_iCycles_cyclesCross_tmul, moduleCat_iCycles_cyclesMap_apply, hz, hw, map_add,
      map_zsmul_unit]
    refine (congrArg₂ (· + (ComplexShape.down I).ε (p + 1) • ·)
      (ι_tensorHom_apply (𝟙 K) S.g p (q + 1) (m + 1) (add_add_one_eq h) _ b)
      (ι_tensorHom_apply (𝟙 K) S.g (p + 1) q (m + 1) (add_one_add_eq h) a _)).trans ?_
    simp only [hgb', TensorProduct.tmul_zero, map_zero, smul_zero, add_zero,
      HomologicalComplex.id_f, ModuleCat.id_apply]

variable (K L : ChainComplex (ModuleCat.{u} R) I) [∀ q, Projective (cokernel (L.iCycles q))]
  [∀ q, Projective (L.cycles q)]

/-- **The Künneth `Tor` map on a class with an explicit representative.** Let `a` be a chain of `K`,
`a'` a cycle of `K` with class `u`, `b` a chain of `L` and `b'` a cycle of `L` with class `v`, such
that `d b = r • b'` and `r • u = 0`. If `a' ⊗ b + ε(p + 1) • a ⊗ b'` is a cycle, for instance
because `d a = r • a'`, then `HomologicalComplex.homologyToTor` sends its class to `ε(p)` times
Mac Lane's element `⟨u, r, v⟩`, in the summand `Tor₁(Hₚ(K), H_q(L))`. -/
theorem homologyToTor_homologyπ {r : R} (hr : IsSMulRegular R r) {p q m : I} (h : p + q = m)
    {a : K.X (p + 1)} {a' : K.cycles p}
    {b : L.X (q + 1)} {b' : L.cycles q} (hb : L.d (q + 1) q b = r • L.iCycles q b')
    (u : torsionBy R (K.homology p) r) (hu : K.homologyπ p a' = u)
    (v : torsionBy R (L.homology q) r) (hv : L.homologyπ q b' = v)
    (z : (tensorObj K L).cycles (m + 1))
    (hz : (tensorObj K L).iCycles (m + 1) z =
      ιTensorObj K L p (q + 1) (m + 1) (by rw [← add_assoc, h]) (K.iCycles p a' ⊗ₜ[R] b) +
        (ComplexShape.down I).ε (p + 1) •
          ιTensorObj K L (p + 1) q (m + 1) (by rw [add_right_comm, h])
            (a ⊗ₜ[R] L.iCycles q b')) :
    homologyToTor K L m ((tensorObj K L).homologyπ (m + 1) z) =
      (ComplexShape.down I).ε p •
        GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{u} R) 1) (fun x ↦ x.1 + x.2)
          (fun p ↦ K.homology p) (fun q ↦ L.homology q) p q m h
            (ModuleCat.torOneMk hr (K.homology p) (L.homology q) u v) := by
  obtain ⟨x₂, x₁, h₂, h₁, h₃⟩ := exists_presentation_lift L.cyclesComplexShortComplex_shortExact
    L.cyclesComplexShortComplex_X₂ h (L.cyclesMap_cyclesComplexShortComplex_g q) a a' b b' hb z hz
  refine (ModuleCat.mono_iff_injective (homologyTorToHomologyQuotient K L m)).mp inferInstance ?_
  have hl := ConcreteCategory.congr_hom (homologyToTor_comp_homologyTorToHomologyQuotient K L m)
    ((tensorObj K L).homologyπ (m + 1) z)
  have hr' := ConcreteCategory.congr_hom (ι_homologyTorToHomologyQuotient K L p q m h)
    (ModuleCat.torOneMk hr (K.homology p) (L.homology q) u v)
  have ht := ModuleCat.ι_torOneIsoKernel_hom_torOneMk hr
    (L.homologyPresentation_shortExact (q + 1) q (by simp)) u v (h₂.trans hv) h₁
  refine hl.trans <| h₃.trans ?_
  rw [map_zsmul_unit]
  refine .trans ?_ (congrArg ((ComplexShape.down I).ε p • ·) hr').symm
  rw [hu, ← ht]
  -- the signs cancel, and a sign times a composite of morphisms is evaluated by definition
  exact (inv_smul_smul ((ComplexShape.down I).ε p) _).symm.trans
    (by rw [Int.units_inv_eq_self]; rfl)

/-- **The Bockstein of a cross product, through the Künneth `Tor` map.** Let `K ⟶ K ⟶ K'`,
`L ⟶ L ⟶ L'` and `T ⟶ T ⟶ T'` be short exact sequences of complexes whose first maps are
multiplication by a regular element `r`, and let `σ : K ⊗ L ⟶ T` and `μ : K' ⊗ L' ⟶ T'` be
compatible with the projections. For classes `x` of `K'` and `y` of `L'`, the Bockstein of
`μ (x × y)` is the image under `σ` of a class of `K ⊗ L` that
`HomologicalComplex.homologyToTor` sends to `ε(p)` times Mac Lane's element `⟨u, r, v⟩`, where `u`
and `v` are the Bocksteins of `x` and `y`. -/
theorem exists_homologyToTor_eq_torOneMk_δ {r : R} (hr : IsSMulRegular R r)
    {K' L' T T' : ChainComplex (ModuleCat.{u} R) I} {fK : K ⟶ K} {gK : K ⟶ K'} {wK : fK ≫ gK = 0}
    (hK : (ShortComplex.mk fK gK wK).ShortExact) (hfK : fK = r • 𝟙 K)
    {fL : L ⟶ L} {gL : L ⟶ L'} {wL : fL ≫ gL = 0}
    (hL : (ShortComplex.mk fL gL wL).ShortExact) (hfL : fL = r • 𝟙 L)
    {fT : T ⟶ T} {gT : T ⟶ T'} {wT : fT ≫ gT = 0}
    (hT : (ShortComplex.mk fT gT wT).ShortExact) (hfT : fT = r • 𝟙 T)
    (σ : tensorObj K L ⟶ T) (μ : tensorObj K' L' ⟶ T') (hσ : tensorHom gK gL ≫ μ = σ ≫ gT)
    {p q m : I} (h : p + q = m) (x : K'.homology (p + 1)) (y : L'.homology (q + 1))
    (u : torsionBy R (K.homology p) r) (hu : hK.δ (p + 1) p (by simp) x = u)
    (v : torsionBy R (L.homology q) r) (hv : hL.δ (q + 1) q (by simp) y = v) :
    ∃ z : (tensorObj K L).homology (m + 1),
      homologyMap σ (m + 1) z =
          hT.δ (m + 1 + 1) (m + 1) (by simp) (homologyMap μ (m + 1 + 1)
            (homologyCross K' L' (p + 1) (q + 1) (m + 1 + 1)
              (by rw [← add_assoc, add_right_comm p 1 q, h]) (x ⊗ₜ[R] y))) ∧
        homologyToTor K L m z = (ComplexShape.down I).ε p •
          GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{u} R) 1) (fun x ↦ x.1 + x.2)
            (fun p ↦ K.homology p) (fun q ↦ L.homology q) p q m h
              (ModuleCat.torOneMk hr (K.homology p) (L.homology q) u v) := by
  subst hfK hfL hfT
  obtain ⟨a', ha'⟩ := K.moduleCat_homologyπ_surjective p u
  obtain ⟨b', hb'⟩ := L.moduleCat_homologyπ_surjective q v
  obtain ⟨a, x₀, ha, hx₀, rfl⟩ :=
    hK.moduleCat_exists_d_eq_of_δ_eq (p + 1) p (by simp) x a' (hu.trans ha'.symm)
  obtain ⟨b, y₀, hb, hy₀, rfl⟩ :=
    hL.moduleCat_exists_d_eq_of_δ_eq (q + 1) q (by simp) y b' (hv.trans hb'.symm)
  have hsmul (C : ChainComplex (ModuleCat.{u} R) I) (i : I) (c : C.X i) :
      ((r • 𝟙 C).f i).hom c = r • c := by
    rw [smul_f_apply, HomologicalComplex.id_f, ModuleCat.hom_smul, LinearMap.smul_apply,
      ModuleCat.id_apply]
  dsimp only at ha hb
  rw [hsmul] at ha hb
  let z := (tensorObj K L).moduleCatCyclesMk (bocksteinChain h a a' b b') m
    ((ComplexShape.down I).next_eq' (by simp)) (d_bocksteinChain h ha hb)
  have hz : (tensorObj K L).iCycles (m + 1) z = bocksteinChain h a a' b b' :=
    iCycles_moduleCatCyclesMk ..
  refine ⟨(tensorObj K L).homologyπ (m + 1) z, ?_, homologyToTor_homologyπ K L hr h hb u ha' v hb'
    z hz⟩
  rw [moduleCat_homologyCross_tmul, moduleCat_homologyMap_homologyπ,
    moduleCat_homologyMap_homologyπ]
  symm
  refine hT.moduleCat_δ_homologyπ _ _ _ _ (σ.f _ (ιTensorObj K L (p + 1) (q + 1) (m + 1 + 1)
    (add_add_one_eq (add_one_add_eq h)) (a ⊗ₜ[R] b))) ?_ _ ?_
  · refine (ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom hσ (m + 1 + 1)) _).symm.trans ?_
    refine (congrArg (μ.f _) (ι_tensorHom_apply gK gL _ _ _ _ a b)).trans ?_
    refine .trans ?_ (moduleCat_iCycles_cyclesMap_apply _ _ μ _).symm
    rw [moduleCat_iCycles_cyclesCross_tmul]
    exact congrArg (μ.f _) (congrArg (ιTensorObj K' L' (p + 1) (q + 1) _ _)
      (congrArg₂ (· ⊗ₜ[R] ·) hx₀ hy₀))
  · refine .trans ?_ (Hom.comm_apply σ (m + 1 + 1) (m + 1) _).symm
    refine .trans ?_ (congrArg (σ.f _) (d_tmul_eq_smul_bocksteinChain h ha hb)).symm
    rw [hsmul, map_smul, ← hz, moduleCat_iCycles_cyclesMap_apply]

end HomologicalComplex
