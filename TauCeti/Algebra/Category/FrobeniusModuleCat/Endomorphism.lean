/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.LinearAlgebra.End.SemilinearCentralizer

/-!
# Endomorphisms, automorphisms, and fixed-ring linearity of Frobenius modules

For a commutative ring `S` with endomorphism `σ : S →+* S`, scaling horizontal morphisms by
elements of the fixed subring `σ.eqLocus (RingHom.id S)` preserves the intertwining square, making
`FrobeniusModuleCat σ` linear over `σ.eqLocus (RingHom.id S)` and giving `End M` an algebra
structure over it.

When `S` is a `k`-algebra fixed by `σ` and `M.carrier` carries a compatible `k`-module structure,
`End M` is ring-isomorphic to `TauCeti.semilinearCentralizer k σ hσ M.frobenius` and `Aut M` to
its unit group. Over a field `K` with `K^{σ = 1} ⊆ range (algebraMap F K)`,
`TauCeti.FrobeniusModuleCat.span_range_frobenius` yields the Lawrence–Venkatesh descent and
dimension bound `dim_F B ≤ (dim_K M)²` for any `F`-algebra realization `B ≃+* End M`, without
requiring `σ` to be invertible or an ambient `Module F M.carrier` instance.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §2.1, Lemma 2.1.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque 355 (2013), §3.1.2 and Appendix A.5.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.FrobeniusModuleCat

section FixedRingLinear

variable {S : Type u} [CommRing S] {σ : S →+* S}

/-- `FrobeniusModuleCat σ` is linear over the fixed subring `σ.eqLocus (RingHom.id S)`. -/
noncomputable instance : Linear (σ.eqLocus (RingHom.id S)) (FrobeniusModuleCat σ) where
  homModule M N :=
    have hsmul (c : σ.eqLocus (RingHom.id S)) (f : M ⟶ N) :
        (ModuleCat.extendScalars σ).map ((c : S) • f.hom.f) ≫ N.linearization.hom =
          M.linearization.hom ≫ ((c : S) • f.hom.f) := by
      have hc : σ (c : S) = (c : S) := c.property
      have hfac : ((c : S) • f.hom.f) = ((c : S) • 𝟙 M.carrier) ≫ f.hom.f := by
        rw [Linear.smul_comp, Category.id_comp]
      rw [hfac, Functor.map_comp, ModuleCat.extendScalars_map_smul_id, hc, Category.assoc,
        map_hom_f_comp_linearization_hom, Linear.smul_comp, Category.id_comp, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp]
    letI : SMul (σ.eqLocus (RingHom.id S)) (M ⟶ N) :=
      ⟨fun c f ↦ homMk ((c : S) • f.hom.f) (hsmul c f)⟩
    Function.Injective.module (σ.eqLocus (RingHom.id S))
      { toFun := fun f : M ⟶ N ↦ f.hom.f
        map_zero' := zero_hom_f M N
        map_add' := add_hom_f }
      (fun _ _ h ↦ hom_ext h)
      (fun c f ↦ homMk_hom_f ((c : S) • f.hom.f) (hsmul c f))
  smul_comp _ _ _ c f g := hom_ext <| by
    change (homMk ((c : S) • f.hom.f) _).hom.f ≫ g.hom.f =
      (homMk ((c : S) • (f ≫ g).hom.f) _).hom.f
    rw [homMk_hom_f, homMk_hom_f, comp_hom_f, Linear.smul_comp]
  comp_smul _ _ _ f c g := hom_ext <| by
    change f.hom.f ≫ (homMk ((c : S) • g.hom.f) _).hom.f =
      (homMk ((c : S) • (f ≫ g).hom.f) _).hom.f
    rw [homMk_hom_f, homMk_hom_f, comp_hom_f, Linear.comp_smul]

/-- Scalar multiplication by a fixed element acts on the underlying module map. -/
@[simp]
theorem smul_hom_f {M N : FrobeniusModuleCat σ} (c : σ.eqLocus (RingHom.id S)) (f : M ⟶ N) :
    (c • f).hom.f = (c : S) • f.hom.f :=
  homMk_hom_f _ _

/-- The canonical map from a base ring fixed by `σ` into `σ.eqLocus (RingHom.id S)`. -/
def fixedRingHom (k : Type*) [CommSemiring k] [Algebra k S]
    (hσ : ∀ a : k, σ (algebraMap k S a) = algebraMap k S a) :
    k →+* σ.eqLocus (RingHom.id S) where
  toFun a := ⟨algebraMap k S a, hσ a⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

@[simp]
theorem coe_fixedRingHom_apply (k : Type*) [CommSemiring k] [Algebra k S]
    (hσ : ∀ a : k, σ (algebraMap k S a) = algebraMap k S a) (a : k) :
    (fixedRingHom k hσ a : S) = algebraMap k S a :=
  (rfl)

end FixedRingLinear

section HomSubmodule

variable (k : Type*) {S : Type u} [CommSemiring k] [CommRing S] [Algebra k S] {σ : S →+* S}
  (hσ : ∀ a : k, σ (algebraMap k S a) = algebraMap k S a)

/-- The `k`-submodule of `S`-linear maps `M →ₗ[S] N` intertwining the Frobenius operators. -/
def homSubmodule (M N : FrobeniusModuleCat σ)
    [Module k N.carrier] [IsScalarTower k S N.carrier] :
    Submodule k (M.carrier →ₗ[S] N.carrier) where
  carrier := {f | ∀ m, f (M.frobenius m) = N.frobenius (f m)}
  zero_mem' m := by simp
  add_mem' {f g} hf hg m := by simp [hf m, hg m]
  smul_mem' a f hf m := by
    simp only [LinearMap.smul_apply]
    rw [hf m, ← algebraMap_smul S a (f m), LinearMap.map_smulₛₗ, hσ a, algebraMap_smul]

@[simp]
theorem mem_homSubmodule_iff (M N : FrobeniusModuleCat σ)
    [Module k N.carrier] [IsScalarTower k S N.carrier] {f : M.carrier →ₗ[S] N.carrier} :
    f ∈ homSubmodule k hσ M N ↔ ∀ m, f (M.frobenius m) = N.frobenius (f m) :=
  Iff.rfl

/-- For `N = M`, `homSubmodule` is the underlying submodule of `semilinearCentralizer`. -/
@[simp]
theorem homSubmodule_self (M : FrobeniusModuleCat σ)
    [Module k M.carrier] [IsScalarTower k S M.carrier] :
    homSubmodule k hσ M M = (semilinearCentralizer k σ hσ M.frobenius).toSubmodule := by
  ext f
  simp [mem_homSubmodule_iff, mem_semilinearCentralizer_iff (hσ := hσ)]

/-- Ring isomorphism between `End M` and the semilinear centralizer of `M.frobenius`. -/
noncomputable def endRingEquivSemilinearCentralizer (M : FrobeniusModuleCat σ)
    [Module k M.carrier] [IsScalarTower k S M.carrier] :
    End M ≃+* semilinearCentralizer k σ hσ M.frobenius where
  toFun f := ⟨f.asHom.hom.f.hom, (mem_semilinearCentralizer_iff (hσ := hσ)).mpr
    (map_frobenius f.asHom)⟩
  invFun g := End.of (homMkOfFrobenius (ModuleCat.ofHom g.val)
    ((mem_semilinearCentralizer_iff (hσ := hσ)).mp g.property))
  left_inv f := End.ext (hom_ext (by
    dsimp only
    rw [homMkOfFrobenius_hom_f]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)))
  right_inv g := Subtype.ext (by
    dsimp only
    rw [homMkOfFrobenius_hom_f]
    rfl)
  map_mul' f g := Subtype.ext (by
    ext m
    change (g.asHom ≫ f.asHom).hom.f m = f.asHom.hom.f (g.asHom.hom.f m)
    rw [comp_hom_f, ModuleCat.comp_apply])
  map_add' f g := Subtype.ext (by ext m; simp)

@[simp]
theorem coe_endRingEquivSemilinearCentralizer_apply {M : FrobeniusModuleCat σ}
    [Module k M.carrier] [IsScalarTower k S M.carrier] (f : End M) :
    (endRingEquivSemilinearCentralizer k hσ M f : Module.End S M.carrier) = f.asHom.hom.f.hom :=
  (rfl)

@[simp]
theorem endRingEquivSemilinearCentralizer_symm_apply_asHom_hom_f {M : FrobeniusModuleCat σ}
    [Module k M.carrier] [IsScalarTower k S M.carrier]
    (g : semilinearCentralizer k σ hσ M.frobenius) :
    ((endRingEquivSemilinearCentralizer k hσ M).symm g).asHom.hom.f = ModuleCat.ofHom g.val := by
  exact homMkOfFrobenius_hom_f _ _

/-- Compatibility of `endRingEquivSemilinearCentralizer` with scalars from `k`. -/
theorem endRingEquivSemilinearCentralizer_symm_algebraMap_asHom_hom_f {M : FrobeniusModuleCat σ}
    [Module k M.carrier] [IsScalarTower k S M.carrier] (a : k) :
    ((endRingEquivSemilinearCentralizer k hσ M).symm
      (algebraMap k (semilinearCentralizer k σ hσ M.frobenius) a)).asHom.hom.f =
      algebraMap k S a • 𝟙 M.carrier := by
  apply ModuleCat.hom_ext
  ext m
  simp only [endRingEquivSemilinearCentralizer_symm_apply_asHom_hom_f, ModuleCat.hom_ofHom,
    Subalgebra.coe_algebraMap, Module.algebraMap_end_apply, ModuleCat.hom_smul,
    ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply, algebraMap_smul]

/-- Algebra isomorphism over the fixed subring `σ.eqLocus (RingHom.id S)` between `End M` and the
semilinear centralizer of `M.frobenius`. -/
noncomputable def endAlgEquivSemilinearCentralizer (M : FrobeniusModuleCat σ) :
    End M ≃ₐ[σ.eqLocus (RingHom.id S)]
      semilinearCentralizer (σ.eqLocus (RingHom.id S)) σ
        (fun a : σ.eqLocus (RingHom.id S) ↦ (a.property : σ (a : S) = (a : S))) M.frobenius := by
  let hfix : ∀ a : σ.eqLocus (RingHom.id S),
      σ (algebraMap (σ.eqLocus (RingHom.id S)) S a) =
        algebraMap (σ.eqLocus (RingHom.id S)) S a := fun a ↦ a.property
  refine AlgEquiv.ofCommutes
    (endRingEquivSemilinearCentralizer (σ.eqLocus (RingHom.id S)) hfix M) fun a ↦
      Subtype.ext <| LinearMap.ext fun m ↦ ?_
  rw [coe_endRingEquivSemilinearCentralizer_apply]
  have ha : (algebraMap (σ.eqLocus (RingHom.id S)) (End M) a).asHom =
      a • (𝟙 M : M ⟶ M) := by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  rw [ha, smul_hom_f, id_hom_f, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, Subalgebra.coe_algebraMap, Module.algebraMap_end_apply]
  rfl

/-- Group isomorphism between `Aut M` and the units of the semilinear centralizer of
`M.frobenius`. -/
noncomputable def autMulEquivUnitsSemilinearCentralizer (M : FrobeniusModuleCat σ)
    [Module k M.carrier] [IsScalarTower k S M.carrier] :
    Aut M ≃* (semilinearCentralizer k σ hσ M.frobenius)ˣ :=
  (Aut.unitsEndEquivAut (X := M)).symm.trans
    (Units.mapEquiv (endRingEquivSemilinearCentralizer k hσ M).toMulEquiv)

@[simp]
theorem coe_autMulEquivUnitsSemilinearCentralizer_apply {M : FrobeniusModuleCat σ}
    [Module k M.carrier] [IsScalarTower k S M.carrier] (e : Aut M) :
    ((autMulEquivUnitsSemilinearCentralizer k hσ M e :
        semilinearCentralizer k σ hσ M.frobenius) : Module.End S M.carrier) =
      e.asIso.hom.hom.f.hom := by
  simp [autMulEquivUnitsSemilinearCentralizer]

end HomSubmodule

section Descent

variable {F : Type*} {K : Type u} [CommRing F] [Field K] [Algebra F K] {σ : K →+* K}
  (hσ : ∀ a : F, σ (algebraMap F K a) = algebraMap F K a)

/-- **Descent of linear independence for horizontal morphisms.** If every `σ`-fixed element of `K`
lies in the image of `F`, any `F`-linearly independent family of horizontal maps `M → N` remains
`K`-linearly independent in `M.carrier →ₗ[K] N.carrier`. No invertibility of `σ` is assumed. -/
theorem linearIndependent_homSubmodule
    (hfix : ∀ x : K, σ x = x → x ∈ (algebraMap F K).range)
    {M N : FrobeniusModuleCat σ} [Module F N.carrier] [IsScalarTower F K N.carrier]
    {ι : Type*} {f : ι → homSubmodule F hσ M N} (hf : LinearIndependent F f) :
    LinearIndependent K fun i ↦ (f i : M.carrier →ₗ[K] N.carrier) := by
  let P : (M.carrier →ₗ[K] N.carrier) →ₛₗ[σ] (M.carrier → N.carrier) :=
    { toFun := fun g ↦ N.frobenius ∘ g
      map_add' := fun g h ↦ funext fun m ↦ map_add N.frobenius (g m) (h m)
      map_smul' := fun a g ↦ funext fun m ↦ map_smulₛₗ N.frobenius a (g m) }
  let Q : (M.carrier →ₗ[K] N.carrier) →ₗ[K] (M.carrier → N.carrier) :=
    { toFun := fun g ↦ g ∘ M.frobenius
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hQ : Function.Injective Q := fun g h hgh ↦ by
    have hker : Submodule.span K (Set.range M.frobenius) ≤ LinearMap.ker (g - h) :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨m, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
        exact congr_fun hgh m
    rw [M.span_range_frobenius, top_le_iff] at hker
    exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp hker)
  exact LinearIndependent.extend_scalars_of_semilinear_eq hfix P Q hQ
    (fun i ↦ funext fun m ↦ ((f i).property m).symm)
    (hf.map' (homSubmodule F hσ M N).subtype (Submodule.ker_subtype _))

/-- If every `σ`-fixed element of `K` lies in the image of `F`, then
`rank_F Hom(M, N) ≤ dim_K M · dim_K N` for any finite-dimensional `M, N`. -/
theorem rank_homSubmodule_le
    (hfix : ∀ x : K, σ x = x → x ∈ (algebraMap F K).range)
    (M N : FrobeniusModuleCat σ) [Module F N.carrier] [IsScalarTower F K N.carrier]
    [FiniteDimensional K M.carrier] [FiniteDimensional K N.carrier] :
    Module.rank F (homSubmodule F hσ M N) ≤
      (Module.finrank K M.carrier * Module.finrank K N.carrier : ℕ) := by
  refine rank_le fun s hs ↦ ?_
  have h := (linearIndependent_homSubmodule hσ hfix
    (f := fun i : s ↦ (i : homSubmodule F hσ M N)) hs).fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_linearMap] at h

end Descent

section Dimension

variable {F : Type*} {K : Type u} [Field F] [Field K] [Algebra F K] {σ : K →+* K}

/-- Cardinal rank bound for the endomorphism algebra of a finite-dimensional Frobenius module. -/
theorem rank_semilinearCentralizer_frobenius_le
    (hσ : ∀ a : F, σ (algebraMap F K a) = algebraMap F K a)
    (hfix : ∀ x : K, σ x = x → x ∈ (algebraMap F K).range)
    (M : FrobeniusModuleCat σ) [Module F M.carrier] [IsScalarTower F K M.carrier]
    [FiniteDimensional K M.carrier] :
    Module.rank F (semilinearCentralizer F σ hσ M.frobenius) ≤
      (Module.finrank K M.carrier ^ 2 : ℕ) := by
  rw [sq, ← Subalgebra.rank_toSubmodule, ← homSubmodule_self F hσ M]
  exact rank_homSubmodule_le hσ hfix M M

/-- Cardinal rank bound `rank_F B ≤ (dim_K M)²` for any `F`-algebra realizing `End M` compatibly
with `F`. No ambient `Module F M.carrier` instance is required. -/
theorem rank_le_of_ringEquiv_end
    (hσ : ∀ a : F, σ (algebraMap F K a) = algebraMap F K a)
    (hfix : ∀ x : K, σ x = x → x ∈ (algebraMap F K).range)
    (M : FrobeniusModuleCat σ) [FiniteDimensional K M.carrier]
    {B : Type*} [Ring B] [Algebra F B] (e : B ≃+* End M)
    (he : ∀ a : F, (e (algebraMap F B a)).asHom.hom.f = algebraMap F K a • 𝟙 M.carrier) :
    Module.rank F B ≤ (Module.finrank K M.carrier ^ 2 : ℕ) := by
  let _ : Module F M.carrier := Module.compHom M.carrier (algebraMap F K)
  have _ : IsScalarTower F K M.carrier := ⟨fun a x m ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let eAlg : B ≃ₐ[F] semilinearCentralizer F σ hσ M.frobenius :=
    AlgEquiv.ofCommutes (e.trans (endRingEquivSemilinearCentralizer F hσ M)) fun a ↦
      Subtype.ext <| LinearMap.ext fun m ↦ by
        rw [RingEquiv.trans_apply, coe_endRingEquivSemilinearCentralizer_apply, he a,
          ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
          Subalgebra.coe_algebraMap, Module.algebraMap_end_apply, algebraMap_smul]
  refine rank_le fun s hs ↦ ?_
  let eAlgLin : B →ₗ[F] homSubmodule F hσ M M :=
    { toFun := fun b ↦ ⟨(eAlg b).val, (mem_homSubmodule_iff F hσ M M).mpr
        ((mem_semilinearCentralizer_iff (hσ := hσ)).mp (eAlg b).property)⟩
      map_add' := fun x y ↦ Subtype.ext (by simp)
      map_smul' := fun a x ↦ Subtype.ext (by simp) }
  have hker : LinearMap.ker eAlgLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr fun _ _ hxy ↦
      eAlg.injective (Subtype.ext (congrArg (fun z : homSubmodule F hσ M M ↦ z.val) hxy))
  have h := (linearIndependent_homSubmodule hσ hfix (M := M) (N := M)
    (f := fun i : s ↦ eAlgLin (i : B)) (hs.map' eAlgLin hker)).fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_linearMap, ← sq] at h

/-- Any `F`-algebra realizing `End M` compatibly with `F` is finite-dimensional over `F` when `M`
is finite-dimensional over `K` and `K^{σ = 1} ⊆ range (algebraMap F K)`. No ambient
`Module F M.carrier` instance is required. -/
theorem finiteDimensional_of_ringEquiv_end
    (hσ : ∀ a : F, σ (algebraMap F K a) = algebraMap F K a)
    (hfix : ∀ x : K, σ x = x → x ∈ (algebraMap F K).range)
    (M : FrobeniusModuleCat σ) [FiniteDimensional K M.carrier]
    {B : Type*} [Ring B] [Algebra F B] (e : B ≃+* End M)
    (he : ∀ a : F, (e (algebraMap F B a)).asHom.hom.f = algebraMap F K a • 𝟙 M.carrier) :
    FiniteDimensional F B :=
  Module.rank_lt_aleph0_iff.1
    ((rank_le_of_ringEquiv_end hσ hfix M e he).trans_lt Cardinal.natCast_lt_aleph0)

/-- Dimension bound `dim_F B ≤ (dim_K M)²` for any `F`-algebra realizing `End M` compatibly with
`F`. No ambient `Module F M.carrier` instance is required. -/
theorem finrank_le_of_ringEquiv_end
    (hσ : ∀ a : F, σ (algebraMap F K a) = algebraMap F K a)
    (hfix : ∀ x : K, σ x = x → x ∈ (algebraMap F K).range)
    (M : FrobeniusModuleCat σ) [FiniteDimensional K M.carrier]
    {B : Type*} [Ring B] [Algebra F B] (e : B ≃+* End M)
    (he : ∀ a : F, (e (algebraMap F B a)).asHom.hom.f = algebraMap F K a • 𝟙 M.carrier) :
    Module.finrank F B ≤ Module.finrank K M.carrier ^ 2 :=
  Module.finrank_le_of_rank_le (rank_le_of_ringEquiv_end hσ hfix M e he)

end Dimension

end TauCeti.FrobeniusModuleCat
