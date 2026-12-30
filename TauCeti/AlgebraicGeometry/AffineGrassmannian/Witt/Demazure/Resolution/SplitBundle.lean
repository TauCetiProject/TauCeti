/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.GrassmannianBundle
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Minuscule
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Splitting
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.LinearAlgebra.Quotient.Exact

/-!
# The second step of the Demazure resolution as a bundle of Grassmannians of a split bundle

Let `p` be a prime, `k` a commutative ring, and `μ : Fin n → ℕ` with exactly `n - 1`
parts nonzero. The truncation `D_{min(μ, 1)}` of the Demazure resolution `D_μ` is the Grassmannian
`P = G(n - 1, kⁿ)` on perfect `k`-algebras
(`TauCeti.AffineGrassmannian.wittDemazureResolutionIsoGrassmannianPoints`). On `P` there is the
universal exact sequence `0 → S → 𝒪ⁿ → Q → 0`, in which `S` is a line bundle.

Let `Λ` be the lattice of a point of `D_{min(μ, 1)}` over a perfect algebra `A`, and write `S` and
`Q` also for the pullbacks to `A` of these bundles. The reduction `Λ / p Λ` is an extension of
`Λ / p W(A)ⁿ ≅ S` by `p W(A)ⁿ / p Λ ≅ Aⁿ / S ≅ Q`. Since `S` is a line bundle, the Teichmüller
expansion `v ≡ [v₀] + p [v₁^{1/p}]` modulo `p²` splits this extension: the map
`v ↦ (v₀, v₁^{1/p} mod S)` is additive, although `v ↦ v₁^{1/p}` is not
(`TauCeti.AffineGrassmannian.wittLatticeSplitting`). This file glues these splittings over the
affine opens of a perfect scheme over `P`, and concludes that `D_μ`, for `μ` with parts at most two,
is the Grassmannian bundle of quotients of `S ⊕ Q` of rank `#{j | 1 < μ j}` over `P`. The bundle
`S ⊕ Q` lives on the Grassmannian `P` itself and not only on its perfection.

## Main results

* `TauCeti.AffineGrassmannian.exists_reducedLatticeBundle_iso_biprod`: the bundle of reductions of
  the universal lattice is the direct sum of the kernel and the quotient classified by the map to
  the Grassmannian.
* `TauCeti.AffineGrassmannian.exists_iso_grassmannianOver_biprod`: `D_μ` has the same points over
  perfect `k`-algebras as the relative Grassmannian of `S ⊕ Q` over `P`, and the truncation is the
  projection to `P`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), Appendix B, for the case of rank two.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

open CategoryTheory AlgebraicGeometry CommAlgCat Finset Limits TauCeti.CommAlgCat WittVector
  TauCeti.WittVector
open scoped Module.Grassmannian TensorProduct

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p n d : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {μ : Fin n → ℕ}

/-- The sections of a direct sum of two modules over an open `U` are the pairs of sections. -/
private noncomputable def biprodSectionsEquiv {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens) :
    Γ(M ⊞ N, U) ≃ₗ[Γ(X, U)] Γ(M, U) × Γ(N, U) :=
  haveI := preservesBinaryBiproducts_of_preservesBiproducts (Scheme.Modules.sectionsFunctor U)
  -- By definition `sectionsFunctor U` takes a module to its sections over `U`.
  (Scheme.Modules.sectionsFunctor U).mapBiprodLinearEquiv M N

private theorem biprodSectionsEquiv_apply {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)
    (s : Γ(M ⊞ N, U)) : biprodSectionsEquiv M N U s =
      ((biprod.fst : M ⊞ N ⟶ M).app U s, (biprod.snd : M ⊞ N ⟶ N).app U s) :=
  haveI := preservesBinaryBiproducts_of_preservesBiproducts (Scheme.Modules.sectionsFunctor U)
  ((Scheme.Modules.sectionsFunctor U).mapBiprodLinearEquiv_apply M N s).trans
    (Prod.ext (Scheme.Modules.sectionsFunctor_map_hom_apply ..)
      (Scheme.Modules.sectionsFunctor_map_hom_apply ..))

section Splitting

variable {X : Over (Spec (.of k))} [Scheme.IsPerfect X.left p]
  (hd : #{i | 0 < min (μ i) 1} = d)
  (f : X.left ⟶ Scheme.Modules.grassmannian (tilde (ModuleCat.of (CommRingCat.of k) (Fin n → k))) d)
  (hf : f ≫ Scheme.Modules.grassmannianToBase _ d = X.hom)
  (y : (perfectPointsFunctor p k).obj X ⟶
      perfectAlgebraWittDemazureResolution p n (fun j ↦ min (μ j) 1) k)
  (hy : y ≫ (wittDemazureResolutionIsoGrassmannianPoints p n k (fun _ ↦ min_le_right _ _) hd).hom =
    (perfectPointsFunctor p k).map (Over.homMk f hf))

include hy in
/-- A section of `𝒪ⁿ` over `U` with coordinates `w₀`, for `w` in `W(Γ(X, U))ⁿ`, vanishes in the
classified quotient exactly when `w` lies in the lattice of the chain `y` over `U`. -/
private theorem classifiedQuotientπ_eq_zero_iff (U : X.left.affineOpens)
    (w : Fin n → WittVector p Γ(X.left, U.val)) :
    (X.hom.grassmannianClassifiedQuotientπ f hf).appₗ U
        (X.hom.pullbackTildePiSectionsEquiv (Fin n) U.val fun i ↦ (w i).coeff 0) = 0 ↔
      (fun i ↦ algebraMap _ (Localization.Away (p : WittVector p Γ(X.left, U.val))) (w i)) ∈
        (affineOpenDemazureSublattice y U).lattice := by
  let := X.hom.sectionsAlgebra U.val
  -- Over `U`, the map `f` classifies the point `N` of the Grassmannian attached to the chain.
  let N := (wittDemazureResolutionIsoGrassmannian p n k (fun _ ↦ min_le_right _ _) hd).hom.app
    (X.perfectSectionsAlg U.val) (affineOpenDemazureSublattice y U)
  have hN : Module.Grassmannian.toSchemeHom N = U.property.fromSpec ≫ f ≫
      (Scheme.Modules.grassmannianTildeIso
        (ModuleCat.of (CommRingCat.of k) (Fin n → k)) d).hom := by
    refine (wittDemazureResolutionIsoGrassmannianPoints_hom_app_left p n k
      (fun _ ↦ min_le_right _ _) hd (S := X.perfectSectionsAlg U.val)
      (affineOpenDemazureSublattice y U)).symm.trans ?_
    refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
    refine (congrArg (fun z ↦ Over.Hom.left z) ?_).trans
      ((perfectPointsFunctor_map_app_apply_left (Over.homMk f hf :
        X ⟶ Over.mk (Scheme.Modules.grassmannianToBase _ d)) _).trans
          (congrArg (· ≫ f) U.property.fromSpecOver_left))
    exact (congrArg _ (affineOpenDemazureSublattice_def y U)).trans
      ((NatTrans.comp_app_apply ..).symm.trans congr(($hy).app _ _))
  have h := X.hom.ker_appₗ_grassmannianClassifiedQuotientπ_tilde _ d f hf U N hN
  rw [← LinearMap.mem_ker, h]
  refine (iff_of_eq (congrArg (· ∈ _) (X.hom.pullbackTildePiSectionsEquiv_apply_of_isAffineOpen
    (Fin n) U.property fun i ↦ (w i).coeff 0))).trans ((Submodule.mem_map_equiv ..).trans ?_)
  rw [LinearEquiv.symm_apply_apply]
  exact mem_wittDemazureResolutionIsoGrassmannian_hom_app_iff k (fun _ ↦ min_le_right _ _) hd
    (LinearEquiv.apply_symm_apply _ _)

include hy in
/-- The product of the first step of the chain `y` over `U` and its quotient is the module of
sections over `U` of the direct sum of the classified kernel and quotient. -/
private theorem exists_wittFirstStep_prod_equiv (U : X.left.affineOpens)
    [CharP Γ(X.left, U.val) p] :
    letI x := affineOpenDemazureSublattice y U
    haveI : PerfectRing Γ(X.left, U.val) p :=
      (CommAlgCat.isPerfectFpAlgebra_iff.1 (X.perfectSectionsAlg (p := p) U.val).property).1
    letI K := X.hom.grassmannianClassifiedKernel f hf
    letI Q := (X.hom.grassmannianClassifiedQuotient f hf).obj
    ∃ e : ((wittFirstStep x).toSubmodule × (Fin n → Γ(X.left, U.val)) ⧸
          (wittFirstStep x).toSubmodule) ≃ₗ[Γ(X.left, U.val)] Γ(K ⊞ Q, U.val),
      ∀ (s : (wittFirstStep x).toSubmodule) (v : Fin n → Γ(X.left, U.val)),
        (X.hom.grassmannianClassifiedKernelι f hf).app U.val
            ((biprod.fst : K ⊞ Q ⟶ K).app U.val (e (s, Submodule.Quotient.mk v))) =
          X.hom.pullbackTildePiSectionsEquiv (Fin n) U.val s ∧
        (biprod.snd : K ⊞ Q ⟶ Q).app U.val (e (s, Submodule.Quotient.mk v)) =
          (X.hom.grassmannianClassifiedQuotientπ f hf).app U.val
            (X.hom.pullbackTildePiSectionsEquiv (Fin n) U.val v) := by
  have : PerfectRing Γ(X.left, U.val) p :=
    (CommAlgCat.isPerfectFpAlgebra_iff.1 (X.perfectSectionsAlg (p := p) U.val).property).1
  let x := affineOpenDemazureSublattice y U
  have hexact : Function.Exact ((X.hom.grassmannianClassifiedKernelι f hf).appₗ U.val)
      ((X.hom.grassmannianClassifiedQuotientπ f hf).appₗ U.val) := by
    rw [Scheme.Modules.Hom.coe_appₗ, Scheme.Modules.Hom.coe_appₗ]
    exact Scheme.Modules.exact_app_of_mono
      (X.hom.shortExact_grassmannianClassifiedKernel f hf).exact U.val
  have hinj : Function.Injective ((X.hom.grassmannianClassifiedKernelι f hf).appₗ U.val) := by
    rw [Scheme.Modules.Hom.coe_appₗ]
    exact Scheme.Modules.Hom.app_injective_of_mono _ _
  obtain ⟨e, he⟩ := hexact.exists_linearEquiv_prod_quotient hinj
    (Scheme.Modules.Hom.appₗ_surjective_of_epi_of_isAffineOpen _ _ U.property)
    (X.hom.pullbackTildePiSectionsEquiv (Fin n) U.val) (K := (wittFirstStep x).toSubmodule) <| by
      rw [← hexact.linearMap_ker_eq]
      ext s
      obtain ⟨u, rfl⟩ := (X.hom.pullbackTildePiSectionsEquiv (Fin n) U.val).surjective s
      refine (Submodule.mem_map_equiv ..).trans ?_
      rw [LinearEquiv.symm_apply_apply, mem_wittFirstStep_iff,
        x.step_eq_of_forall_le fun _ ↦ min_le_right _ _, LinearMap.mem_ker]
      have h := classifiedQuotientπ_eq_zero_iff hd f hf y hy U fun i ↦ teichmuller p (u i)
      simp only [teichmuller_coeff_zero] at h
      exact h.symm
  let K := X.hom.grassmannianClassifiedKernel f hf
  let Q := (X.hom.grassmannianClassifiedQuotient f hf).obj
  let b := biprodSectionsEquiv K Q U.val
  refine ⟨e.trans b.symm, fun s v ↦ ?_⟩
  have h := Prod.ext_iff.1 ((biprodSectionsEquiv_apply K Q U.val _).symm.trans
    (b.apply_symm_apply (e (s, Submodule.Quotient.mk v))))
  have he := he s v
  rw [← h.1, ← h.2] at he
  simpa only [Scheme.Modules.Hom.appₗ_apply, LinearEquiv.trans_apply] using he

include hy in
/-- **The Teichmüller splitting over an affine open.** Let `Λ` be the lattice of the chain `y` over
`U`. Then `Λ ⧸ p Λ` is the module of sections over `U` of the direct sum of the classified kernel
and quotient: a vector `w` in `Λ` goes to `w₀` in the kernel, and to the class of the `p`-th root
`t` of `w₁` in the quotient. -/
private theorem exists_sections_splitting (hn : d + 1 = n) (U : X.left.affineOpens) :
    letI K := X.hom.grassmannianClassifiedKernel f hf
    letI Q := (X.hom.grassmannianClassifiedQuotient f hf).obj
    ∃ ρ : (affineOpenLattice (y ≫ perfectAlgebraWittDemazureResolutionToLattice p n _ k)
        U).toSubmodule →ₛₗ[(constantCoeff : WittVector p Γ(X.left, U.val) →+* Γ(X.left, U.val))]
          Γ(K ⊞ Q, U.val),
      Function.Surjective ρ ∧
      LinearMap.ker ρ = Ideal.span {(p : WittVector p Γ(X.left, U.val))} • ⊤ ∧
      ∀ v (w : Fin n → WittVector p Γ(X.left, U.val)) (t : Fin n → Γ(X.left, U.val)),
        v.val = (fun i ↦ algebraMap _ _ (w i)) → (∀ i, t i ^ p = (w i).coeff 1) →
          (X.hom.grassmannianClassifiedKernelι f hf).app U.val
              ((biprod.fst : K ⊞ Q ⟶ K).app U.val (ρ v)) =
            X.hom.pullbackTildePiSectionsEquiv (Fin n) U.val (fun i ↦ (w i).coeff 0) ∧
          (biprod.snd : K ⊞ Q ⟶ Q).app U.val (ρ v) =
            (X.hom.grassmannianClassifiedQuotientπ f hf).app U.val
              (X.hom.pullbackTildePiSectionsEquiv (Fin n) U.val t) := by
  have hp := (X.perfectSectionsAlg (p := p) U.val).property
  obtain ⟨_, hp0⟩ := CommAlgCat.isPerfectFpAlgebra_iff.1 hp
  obtain _ | _ := TauCeti.subsingleton_or_charP_of_natCast_eq_zero (Fact.out : p.Prime) hp0
  · have : Subsingleton (WittVector p Γ(X.left, U.val)) :=
      ⟨fun _ _ ↦ WittVector.ext fun _ ↦ Subsingleton.elim _ _⟩
    have hΓ (E : X.left.Modules) : Subsingleton Γ(E, U.val) :=
      Module.subsingleton Γ(X.left, U.val) _
    have := Module.subsingleton (WittVector p Γ(X.left, U.val)) (affineOpenLattice
      (y ≫ perfectAlgebraWittDemazureResolutionToLattice p n _ k) U).toSubmodule
    exact ⟨0, fun _ ↦ ⟨0, (hΓ _).elim _ _⟩, Subsingleton.elim _ _,
      fun _ _ _ _ _ ↦ ⟨(hΓ _).elim _ _, (hΓ _).elim _ _⟩⟩
  let x := affineOpenDemazureSublattice y U
  have hx := x.step_eq_of_forall_le fun _ ↦ min_le_right _ _
  have : Module.Invertible Γ(X.left, U.val) (wittFirstStep x).toSubmodule :=
    invertible_wittFirstStep (by rw [hd, hn, Fintype.card_fin])
  obtain ⟨e, he⟩ := exists_wittFirstStep_prod_equiv hd f hf y hy U
  let i := LinearEquiv.ofEq _ _
    (congrArg toSubmodule (lattice_affineOpenDemazureSublattice y U)).symm
  refine ⟨e.toLinearMap.comp ((wittLatticeSplitting x).comp i.toLinearMap),
    ?_, ?_, ?_⟩
  · rw [LinearMap.coe_comp, LinearMap.coe_comp]
    exact (LinearEquiv.surjective _).comp
      ((wittLatticeSplitting_surjective x).comp (LinearEquiv.surjective _))
  · rw [LinearEquiv.ker_comp, LinearMap.ker_comp, ker_wittLatticeSplitting,
      Submodule.comap_equiv_eq_map_symm, Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  · rintro ⟨_, hv⟩ w t rfl ht
    have hv' : (fun j ↦
        algebraMap _ (Localization.Away (p : WittVector p Γ(X.left, U.val))) (w j)) ∈
        x.lattice.toSubmodule := (i ⟨_, hv⟩).property
    obtain rfl : (fun j ↦ (w j).teichmullerCoeff 1) = t := funext fun j ↦
      teichmullerCoeff_eq_iff.2 (by rw [pow_one, ht])
    have hi : i ⟨_, hv⟩ = ⟨_, hv'⟩ := Subtype.ext (LinearEquiv.coe_ofEq_apply _ _)
    have h := he ⟨fun j ↦ (w j).coeff 0, coeff_zero_mem_wittFirstStep_iff.2 (hx.ge hv')⟩
      fun j ↦ (w j).teichmullerCoeff 1
    rw [← wittLatticeSplitting_mk hv', ← hi] at h
    exact h

include hy in
/-- **The bundle of reductions is a direct sum.** Let `X` be a perfect scheme over `k`, and let `y`
be a point over `X` of the first step `D_{min(μ, 1)}` of the Demazure resolution, where exactly
`d = n - 1` parts of `μ` are nonzero. Let `f` be the morphism from `X` to the Grassmannian of
quotients of `kⁿ` of rank `d` which corresponds to `y`. Then the reduction of the lattice of `y`
modulo `p` is the direct sum of the kernel and the quotient classified by `f`. Over an affine open
`U`, the section defined by a vector `w` of the lattice has the components `w₀`, in the kernel, and
the class in the quotient of the `p`-th root `t` of `w₁`. -/
theorem exists_reducedLatticeBundle_iso_biprod (hn : d + 1 = n) :
    letI K := X.hom.grassmannianClassifiedKernel f hf
    letI Q := (X.hom.grassmannianClassifiedQuotient f hf).obj
    letI x := y ≫ perfectAlgebraWittDemazureResolutionToLattice p n _ k
    ∃ e : (reducedLatticeBundle x).obj ≅ K ⊞ Q, ∀ (U : X.left.affineOpens)
        (v : (affineOpenLattice x U).toSubmodule) (w : Fin n → WittVector p Γ(X.left, U.val))
        (t : Fin n → Γ(X.left, U.val)),
      v.val = (fun i ↦ algebraMap _ _ (w i)) → (∀ i, t i ^ p = (w i).coeff 1) →
        (X.hom.grassmannianClassifiedKernelι f hf).app U.val ((biprod.fst : K ⊞ Q ⟶ K).app U.val
            (e.hom.app U.val (affineOpenLatticeToBundle x U v))) =
          X.hom.pullbackTildePiSectionsEquiv (Fin n) U.val (fun i ↦ (w i).coeff 0) ∧
        (biprod.snd : K ⊞ Q ⟶ Q).app U.val (e.hom.app U.val (affineOpenLatticeToBundle x U v)) =
          (X.hom.grassmannianClassifiedQuotientπ f hf).app U.val
            (X.hom.pullbackTildePiSectionsEquiv (Fin n) U.val t) := by
  choose ρ hρ hker hρ' using exists_sections_splitting hd f hf y hy hn
  obtain ⟨e, he⟩ := exists_reducedLatticeBundle_iso _ ρ hρ hker fun {U V} h v ↦ by
    let K := X.hom.grassmannianClassifiedKernel f hf
    let Q := (X.hom.grassmannianClassifiedQuotient f hf).obj
    let φ := (X.left.presheaf.map (homOfLE h).op).hom
    -- Compare the two components, for coordinates `w` of `v` and `p`-th roots `t` of `w₁`.
    obtain ⟨_, -⟩ := CommAlgCat.isPerfectFpAlgebra_iff.1
      (X.perfectSectionsAlg (p := p) U.val).property
    have hv : v.val ∈ standard (WittVector p Γ(X.left, U.val)) (Localization.Away _) (Fin n) := by
      refine (affineOpenDemazureSublattice y U).lattice_le ?_
      rw [lattice_affineOpenDemazureSublattice]
      exact v.property
    choose w hw using mem_standard.1 hv
    choose t ht using fun i ↦ (PerfectRing.bijective_frobenius (p := p)).2 ((w i).coeff 1)
    have h₁ := hρ' U v w t (funext fun i ↦ (hw i).symm) ht
    have h₂ := hρ' V (awayNatCastBaseChangeMap _ (awayNatCastBaseChange_affineOpenLattice _ h) v)
      (fun i ↦ WittVector.map φ (w i)) (fun i ↦ φ (t i)) (by
        rw [coe_awayNatCastBaseChangeMap]
        ext i
        simp [← hw, φ]) fun i ↦ by rw [← map_pow, WittVector.map_coeff]; exact congrArg φ (ht i)
    simp only [WittVector.map_coeff] at h₂
    have hinj (s s' : Γ(K ⊞ Q, V.val))
        (h₁ : (X.hom.grassmannianClassifiedKernelι f hf).app V.val
            ((biprod.fst : K ⊞ Q ⟶ K).app V.val s) =
          (X.hom.grassmannianClassifiedKernelι f hf).app V.val
            ((biprod.fst : K ⊞ Q ⟶ K).app V.val s'))
        (h₂ : (biprod.snd : K ⊞ Q ⟶ Q).app V.val s = (biprod.snd : K ⊞ Q ⟶ Q).app V.val s') :
        s = s' := by
      refine (biprodSectionsEquiv K Q V.val).injective ?_
      rw [biprodSectionsEquiv_apply, biprodSectionsEquiv_apply]
      exact Prod.ext (Scheme.Modules.Hom.app_injective_of_mono _ _ h₁) h₂
    have hc (u : Fin n → Γ(X.left, U.val)) :=
      X.hom.map_pullbackTildePiSectionsEquiv (Fin n) h u
    refine hinj _ _ ?_ ?_
    · rw [Scheme.Modules.Hom.naturality_apply, Scheme.Modules.Hom.naturality_apply, h₁.1, h₂.1, hc]
    · rw [Scheme.Modules.Hom.naturality_apply, h₁.2, h₂.2, ← hc,
        Scheme.Modules.Hom.naturality_apply]
  exact ⟨e, fun U v w t hw ht ↦ he U v ▸ hρ' U v w t hw ht⟩

end Splitting

variable (p k) in
/-- **Two-step Demazure resolutions whose first step has image of rank one modulo `p`.** Let `μ`
have parts at most two, exactly `d = n - 1` of them nonzero. Then the image of the first step of a
chain in the reduction `Aⁿ` of `W(A)ⁿ` modulo `p` is a line bundle. Let `P` be the Grassmannian of
quotients of `kⁿ` of rank `d` over `Spec k`, with universal kernel `S`, which is the bundle of these
images, and universal quotient `Q`.
On perfect `k`-algebras `D_μ` is the relative Grassmannian over `P` of quotients of `S ⊕ Q` of rank
`#{j | 1 < μ j}`. Its projection to `P` is the truncation `D_μ ⟶ D_{min(μ, 1)}`, followed by the
identification of `D_{min(μ, 1)}` with `P`. -/
theorem exists_iso_grassmannianOver_biprod (hμ : ∀ j, μ j ≤ 2)
    (hd : #{j | 0 < μ j} = d) (hn : d + 1 = n) :
    letI G := tilde (ModuleCat.of (CommRingCat.of k) (Fin n → k))
    letI P : Over (Spec (.of k)) := Over.mk (Scheme.Modules.grassmannianToBase G d)
    letI E : P.left.Modules := Scheme.Modules.grassmannianUniversalKernel G d ⊞
      (Scheme.Modules.grassmannianUniversalQuotient G d).obj
    ∃ e : perfectAlgebraWittDemazureResolution p n μ k ≅
        (perfectPointsFunctor p k).obj (E.grassmannianOver P #{j | 1 < μ j}),
      e.hom ≫ (perfectPointsFunctor p k).map (E.grassmannianOverToBase P #{j | 1 < μ j}) =
        perfectAlgebraWittDemazureResolutionTruncation p n μ 1 k ≫
          (wittDemazureResolutionIsoGrassmannianPoints p n k (fun _ ↦ min_le_right _ _)
            (by simpa using hd)).hom := by
  replace hd : #{j | 0 < min (μ j) 1} = d := by simpa using hd
  let G := tilde (ModuleCat.of (CommRingCat.of k) (Fin n → k))
  let P : Over (Spec (.of k)) := Over.mk (Scheme.Modules.grassmannianToBase G d)
  let E : P.left.Modules := Scheme.Modules.grassmannianUniversalKernel G d ⊞
    (Scheme.Modules.grassmannianUniversalQuotient G d).obj
  let e₀ := wittDemazureResolutionIsoGrassmannianPoints p n k
    (ν := fun j ↦ min (μ j) 1) (fun _ ↦ min_le_right _ _) hd
  -- `P` has the same points over perfect algebras as a perfect scheme `X`.
  obtain ⟨X, f, hX, hf⟩ := exists_isPerfect_isIso_perfectPointsFunctor_map p P
  -- The point `e₁.inv` of `D_{min(μ, 1)}` over `X` is universal.
  let e₁ := e₀ ≪≫ (asIso ((perfectPointsFunctor p k).map f)).symm
  have hy : e₁.inv ≫ e₀.hom = (perfectPointsFunctor p k).map f := by simp [e₁]
  have he₁ : e₁.hom ≫ (perfectPointsFunctor p k).map f = e₀.hom := by rw [← hy, e₁.hom_inv_id_assoc]
  obtain ⟨e, he, -⟩ := exists_iso_grassmannianOver_reducedLatticeBundle (m := 1) hμ e₁
  obtain ⟨i, -⟩ := exists_reducedLatticeBundle_iso_biprod hd f.left (Over.w f) e₁.inv hy hn
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (Scheme.Modules.pullback f.left)
  let j : (Scheme.Modules.pullback f.left).obj E ≅ (reducedLatticeBundle
      (e₁.inv ≫ perfectAlgebraWittDemazureResolutionToLattice p n _ k)).obj :=
    (Scheme.Modules.pullback f.left).mapBiprod _ _ ≪≫
      biprod.mapIso (Scheme.Hom.grassmannianUniversalKernelPullbackIso f.left (Over.w f)).symm
        (Scheme.Hom.grassmannianUniversalQuotientPullbackIso f.left (Over.w f)).symm ≪≫ i.symm
  let c : Scheme.Modules.grassmannianOver X _ #{j | 1 < μ j} ⟶ E.grassmannianOver P _ := Over.homMk
    (j.hom.grassmannianComap _ ≫ f.left.pullbackGrassmannianHom E #{j | 1 < μ j}) (by simp)
  have : IsIso ((perfectPointsFunctor p k).map c) :=
    Scheme.Modules.isIso_perfectPointsFunctor_map_grassmannianComap_comp p f E _ j
  have hc : c ≫ E.grassmannianOverToBase P _ = Scheme.Modules.grassmannianOverToBase X _ _ ≫ f :=
    Over.OverMorphism.ext (by simp [c])
  refine ⟨e ≪≫ asIso ((perfectPointsFunctor p k).map c), ?_⟩
  rw [Iso.trans_hom, asIso_hom, Category.assoc, ← Functor.map_comp, hc, Functor.map_comp,
    ← Category.assoc, he, Category.assoc, he₁]

end TauCeti.AffineGrassmannian
