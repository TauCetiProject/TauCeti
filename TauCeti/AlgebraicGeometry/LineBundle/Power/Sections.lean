/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Sections of tensor powers of line bundles: products and pullback

The product of sections of tensor powers of a line bundle
(`AlgebraicGeometry.Scheme.Modules.mulTensorPowSections`) vanishes nowhere exactly where both
factors vanish nowhere, and on a reduced irreducible scheme a product of nonzero sections is
nonzero. Likewise, sections of line bundles of classes `aⁿ` and `bᵐ` have a product in a line bundle
of class `(a * b) ^ (n * m)`
(`InvertibleSheaf.exists_nonvanishingLocus_eq_inf_of_mk_eq_pow`).

Let `f : X ⟶ Y` be a morphism of schemes over `Spec R`, and let `e : f^* L ≅ M` identify the
pullback of a line bundle `L` on `Y` with a line bundle `M` on `X`. A global section of `L^{⊗m}`
pulls back along `f` to a global section of `f^* (L^{⊗m})`, which the `m`-th tensor power of `e`
(`pullbackTensorPowIsoOfIso`) carries to a global section of `M^{⊗m}`. This is a lift of `f` to
global sections (`AlgebraicGeometry.Scheme.Hom.IsSectionLift`), so it is an `R`-linear map
`Γ(Y, L^{⊗m}) →ₗ[R] Γ(X, M^{⊗m})` (`pullbackTensorPowSectionsOfIso`), and the nonvanishing locus
of the image of a section is the preimage of the nonvanishing locus of the section
(`nonvanishingLocus_pullbackTensorPowSectionsOfIso`). It is functorial in `f` and carries products
of sections of `L` to the products of their pullbacks.

Taking for `e` a comparison of twisted canonical lines, this is the pullback of pluriforms along
a morphism with invertible cotangent map, and their restriction to a smooth fiber.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_mulTensorPowSections`: the nonvanishing
  locus of a product is the intersection of those of the factors.
* `AlgebraicGeometry.Scheme.Modules.mulTensorPowSections_ne_zero`: a product of nonzero sections
  on a reduced irreducible scheme is nonzero.
* `InvertibleSheaf.exists_nonvanishingLocus_eq_inf_of_mk_eq_pow`: sections of line bundles of
  classes `aⁿ` and `bᵐ`, with `n, m > 0`, give a section of a line bundle of class
  `(a * b) ^ (n * m)` whose nonvanishing locus is the intersection of theirs;
  `InvertibleSheaf.exists_nonvanishingLocus_eq_inf_iInf_of_mk_eq_pow` is the version for finitely
  many classes.
* `TauCeti.AlgebraicGeometry.pullbackTensorPowSectionsOfIso`: pullback of sections of tensor
  powers along an identification `f^* L ≅ M` of line bundles.
* `TauCeti.AlgebraicGeometry.nonvanishingLocus_pullbackTensorPowSectionsOfIso`: its nonvanishing
  locus is the preimage of that of the section.
* `TauCeti.AlgebraicGeometry.pullbackTensorPowSectionsOfIso_pullbackId` and
  `TauCeti.AlgebraicGeometry.pullbackTensorPowSectionsOfIso_comp`: the identity and composition
  laws.
* `TauCeti.AlgebraicGeometry.pullbackTensorPowSectionsOfIso_tensorPowProdSection` and
  `TauCeti.AlgebraicGeometry.pullbackTensorPowSectionsOfIso_tensorPowSection`: pullback commutes
  with products of sections and with powers of a section.
* `AlgebraicGeometry.Scheme.Modules.smulTensorPowSectionEquiv`: a section `e` of `M` over
  an open `U` which vanishes nowhere on `U` identifies the sections of `M^{⊗n}` over `U` with the
  functions on `U`, through `r ↦ r • eⁿ`.
* `InvertibleSheaf.mapTensorPowIso_succ_hom_hom_app_pullbackSections_tmulRight`: the comparison
  `g^* (L^{⊗(n + 1)}) ≅ (g^* L)^{⊗(n + 1)}` on the pullback of a product of sections.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- **A product of sections of tensor powers vanishes nowhere exactly where both factors vanish
nowhere.** -/
@[simp]
theorem nonvanishingLocus_mulTensorPowSections {U : X.Opens} {m n : ℕ}
    (s : Γ(TauCeti.tensorPow M m, U)) (t : Γ(TauCeti.tensorPow M n, U)) :
    (TauCeti.tensorPow M (n + m)).nonvanishingLocus (mulTensorPowSections s t) =
      (TauCeti.tensorPow M m).nonvanishingLocus s ⊓
        (TauCeti.tensorPow M n).nonvanishingLocus t := by
  rw [mulTensorPowSections_def, nonvanishingLocus_hom_app, nonvanishingLocus_tmulRight]

/-- **Sections of tensor powers on a reduced irreducible scheme have no zero divisors**: the
product of nonzero sections is nonzero (`tmulRight_ne_zero`). -/
theorem mulTensorPowSections_ne_zero [IsReduced X] [IrreducibleSpace X] {U : X.Opens} {m n : ℕ}
    {s : Γ(TauCeti.tensorPow M m, U)} {t : Γ(TauCeti.tensorPow M n, U)} (hs : s ≠ 0)
    (ht : t ≠ 0) : mulTensorPowSections s t ≠ 0 := by
  rw [mulTensorPowSections_def, Ne, ← nonvanishingLocus_eq_bot_iff, nonvanishingLocus_hom_app,
    nonvanishingLocus_eq_bot_iff]
  exact tmulRight_ne_zero hs ht

/-- **Coordinates in a power of a nowhere-vanishing section.** If a section `e` of a line bundle `M`
over an open `U` vanishes nowhere on `U`, then `r ↦ r • eⁿ` identifies the functions on `U` with the
sections of `M^{⊗n}` over `U`. -/
noncomputable def smulTensorPowSectionEquiv {U : X.Opens} {e : Γ(M, U)}
    (he : M.nonvanishingLocus e = U) (n : ℕ) :
    Γ(X, U) ≃ₗ[Γ(X, U)] Γ(TauCeti.tensorPow M n, U) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (tensorPowSection e n)) <| by
    have h := bijective_smul_tensorPowSection e (bijective_smul_of_nonvanishingLocus_eq he) n U
      (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at h
    -- `LinearMap.toSpanSingleton _ _ s` is the function `r ↦ r • s` by definition
    exact h

/-- The equivalence `smulTensorPowSectionEquiv` sends `r` to `r • eⁿ`. This is not a `simp` lemma,
so that `LinearEquiv.apply_symm_apply` and `LinearEquiv.symm_apply_apply` apply to the
equivalence. -/
theorem smulTensorPowSectionEquiv_apply {U : X.Opens} {e : Γ(M, U)}
    (he : M.nonvanishingLocus e = U) (n : ℕ) (r : Γ(X, U)) :
    smulTensorPowSectionEquiv he n r = r • tensorPowSection e n :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

noncomputable section

variable (R : Type u) [CommRing R] {X Y Z : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
  {L : InvertibleSheaf Y} {M : InvertibleSheaf X} (e : (InvertibleSheaf.pullback f).obj L ≅ M)

/-- **Pullback of sections of tensor powers along an identification of line bundles.** For a
morphism `f : X ⟶ Y` over `Spec R` and `e : f^* L ≅ M`, a global section of `L^{⊗m}` pulls back
to a global section of `M^{⊗m}`: its pullback as a section, transported by
`pullbackTensorPowIsoOfIso`. This is the `R`-linear map of the section lift
`AlgebraicGeometry.Scheme.Hom.isSectionLift_of_iso` along that isomorphism. -/
def pullbackTensorPowSectionsOfIso (m : ℕ) :
    Γ(TauCeti.tensorPow L.obj m, ⊤) →ₗ[R] Γ(TauCeti.tensorPow M.obj m, ⊤) :=
  (f.isSectionLift_of_iso (pullbackTensorPowIsoOfIso f e m)).linearMap R

/-- The pullback of a section of `L^{⊗m}` along `e : f^* L ≅ M` is its pullback as a section,
transported by `pullbackTensorPowIsoOfIso`. -/
lemma pullbackTensorPowSectionsOfIso_apply {m : ℕ} (s : Γ(TauCeti.tensorPow L.obj m, ⊤)) :
    pullbackTensorPowSectionsOfIso R f e m s =
      (pullbackTensorPowIsoOfIso f e m).hom.app ⊤
        (f.pullbackSectionsLE (TauCeti.tensorPow L.obj m) ⊤ ⊤ f.preimage_top.ge s) :=
  congrFun (Scheme.Hom.IsSectionLift.coe_linearMap _) s

/-- **The nonvanishing locus of a pulled-back section is the preimage** of the nonvanishing locus
of the section. -/
@[simp]
theorem nonvanishingLocus_pullbackTensorPowSectionsOfIso {m : ℕ}
    (s : Γ(TauCeti.tensorPow L.obj m, ⊤)) :
    (TauCeti.tensorPow M.obj m).nonvanishingLocus (pullbackTensorPowSectionsOfIso R f e m s) =
      f ⁻¹ᵁ (TauCeti.tensorPow L.obj m).nonvanishingLocus s := by
  rw [pullbackTensorPowSectionsOfIso_apply]
  exact (f.isSectionLift_of_iso (pullbackTensorPowIsoOfIso f e m)).nonvanishingLocus_apply s

/-- Pullback of sections of tensor powers is semilinear over the pullback of global functions. -/
@[simp]
theorem pullbackTensorPowSectionsOfIso_smul {m : ℕ} (r : Γ(Y, ⊤))
    (s : Γ(TauCeti.tensorPow L.obj m, ⊤)) :
    pullbackTensorPowSectionsOfIso R f e m (r • s) =
      f.appTop r • pullbackTensorPowSectionsOfIso R f e m s := by
  rw [pullbackTensorPowSectionsOfIso, Scheme.Hom.IsSectionLift.coe_linearMap,
    (f.isSectionLift_of_iso (pullbackTensorPowIsoOfIso f e m)).map_smul]

/-- **Pullback commutes with products of sections**: the pullback of the product of `m` sections of
`L` is the product of their pullbacks, sections of `f^* L` transported by `e : f^* L ≅ M`. -/
@[simp]
theorem pullbackTensorPowSectionsOfIso_tensorPowProdSection {m : ℕ} (s : Fin m → Γ(L.obj, ⊤)) :
    pullbackTensorPowSectionsOfIso R f e m (Scheme.Modules.tensorPowProdSection s) =
      Scheme.Modules.tensorPowProdSection fun a ↦
        e.hom.hom.app ⊤ (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (s a)) := by
  -- `f^* L` as a line bundle has underlying module `f^* L` by definition; `key` is typed with the
  -- latter
  have key (a : (Scheme.Modules.pullback f).obj L.obj ⟶ M.obj) :
      (((Scheme.Modules.pullback f).mapTensorPowIso L.obj m).hom ≫
          TauCeti.tensorPowMap a m).app ⊤ (f.pullbackSectionsLE _ ⊤ ⊤ f.preimage_top.ge
            (Scheme.Modules.tensorPowProdSection s)) =
        Scheme.Modules.tensorPowProdSection fun i ↦
          a.app ⊤ (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (s i)) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowProdSection,
      Scheme.Modules.tensorPowMap_app_tensorPowProdSection]
  rw [pullbackTensorPowSectionsOfIso_apply, pullbackTensorPowIsoOfIso_hom]
  exact key e.hom.hom

/-- **Pullback commutes with powers of a section**: the pullback of `sᵐ` is the `m`-th power of the
pullback of `s`. This is the case of a constant family of
`pullbackTensorPowSectionsOfIso_tensorPowProdSection`. -/
@[simp]
theorem pullbackTensorPowSectionsOfIso_tensorPowSection (s : Γ(L.obj, ⊤)) (m : ℕ) :
    pullbackTensorPowSectionsOfIso R f e m (Scheme.Modules.tensorPowSection s m) =
      Scheme.Modules.tensorPowSection
        (e.hom.hom.app ⊤ (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge s)) m := by
  simpa only [Scheme.Modules.tensorPowProdSection_const] using
    pullbackTensorPowSectionsOfIso_tensorPowProdSection R f e fun _ : Fin m ↦ s

/-- Pullback of sections of tensor powers along the identity is the identity. -/
@[simp]
theorem pullbackTensorPowSectionsOfIso_pullbackId (L : InvertibleSheaf X) (m : ℕ) :
    pullbackTensorPowSectionsOfIso R (𝟙 X) ((InvertibleSheaf.pullbackId X).app L) m =
      LinearMap.id := by
  simp only [pullbackTensorPowSectionsOfIso, pullbackTensorPowIsoOfIso_pullbackId]
  exact Scheme.Hom.linearMap_isSectionLift_of_iso_pullbackId R _

/-- **Pullback of sections of tensor powers is functorial.** For `e : g^* L ≅ M` and
`e' : f^* M ≅ N`, pulling back along `f ≫ g`, with the composite identification
`(f ≫ g)^* L ≅ f^* g^* L ≅ f^* M ≅ N`, is pulling back along `g` and then along `f`. -/
theorem pullbackTensorPowSectionsOfIso_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [f.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))] {L : InvertibleSheaf Z}
    {M : InvertibleSheaf Y} {N : InvertibleSheaf X} (e : (InvertibleSheaf.pullback g).obj L ≅ M)
    (e' : (InvertibleSheaf.pullback f).obj M ≅ N) (m : ℕ) :
    pullbackTensorPowSectionsOfIso R (f ≫ g) (((InvertibleSheaf.pullbackComp f g).app L).symm ≪≫
        (InvertibleSheaf.pullback f).mapIso e ≪≫ e') m =
      pullbackTensorPowSectionsOfIso R f e' m ∘ₗ pullbackTensorPowSectionsOfIso R g e m := by
  simp only [pullbackTensorPowSectionsOfIso, pullbackTensorPowIsoOfIso_comp]
  exact Scheme.Hom.linearMap_isSectionLift_of_iso_comp R f g _ _

end

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open MonoidalCategory

/-- **Products of sections of powers of two classes.** Sections `s` and `t` of line bundles of
classes `aⁿ` and `bᵐ`, with `n, m > 0`, give a section of a line bundle of class `(a * b) ^ (n * m)`
which vanishes nowhere exactly where both `s` and `t` vanish nowhere: the product of `sᵐ` and
`tⁿ`. -/
theorem exists_nonvanishingLocus_eq_inf_of_mk_eq_pow {X : Scheme.{u}} {a b : LineBundleClass X}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {L M : InvertibleSheaf X}
    (hL : LineBundleClass.mk L = a ^ n) (hM : LineBundleClass.mk M = b ^ m) {U : X.Opens}
    (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    ∃ (K : InvertibleSheaf X) (_ : LineBundleClass.mk K = (a * b) ^ (n * m)) (u : Γ(K.obj, U)),
      K.obj.nonvanishingLocus u = L.obj.nonvanishingLocus s ⊓ M.obj.nonvanishingLocus t := by
  obtain ⟨L', hL'⟩ := LineBundleClass.mk_surjective (LineBundleClass.mk L ^ m)
  obtain ⟨s', hs'⟩ := exists_nonvanishingLocus_eq_of_mk_eq_pow hm hL' s
  obtain ⟨M', hM'⟩ := LineBundleClass.mk_surjective (LineBundleClass.mk M ^ n)
  obtain ⟨t', ht'⟩ := exists_nonvanishingLocus_eq_of_mk_eq_pow hn hM' t
  refine ⟨L' ⊗ M', ?_, Scheme.Modules.tmulRight L'.obj t' s',
    (Scheme.Modules.nonvanishingLocus_tmulRight s' t').trans (by rw [hs', ht'])⟩
  rw [LineBundleClass.mk_tensorObj, hL', hM', hL, hM, ← pow_mul, ← pow_mul, mul_comm m n, mul_pow]

/-- **Finite products of sections of powers of classes.** Sections `s i` over an open `U` of line
bundles of classes `aᵢ ^ nᵢ`, with `nᵢ > 0`, for finitely many `i`, give a section over `U` of a
line bundle whose class is a positive power of `∏ aᵢ`, which vanishes nowhere exactly where none of
the `s i` vanishes. -/
theorem exists_nonvanishingLocus_eq_inf_iInf_of_mk_eq_pow {X : Scheme.{u}} {ι : Type*} [Fintype ι]
    {a : ι → LineBundleClass X} {n : ι → ℕ} (hn : ∀ i, 0 < n i) {L : ι → InvertibleSheaf X}
    (hL : ∀ i, LineBundleClass.mk (L i) = a i ^ n i) {U : X.Opens} (s : ∀ i, Γ((L i).obj, U)) :
    ∃ (m : ℕ) (_ : 0 < m) (K : InvertibleSheaf X) (_ : LineBundleClass.mk K = (∏ i, a i) ^ m)
      (u : Γ(K.obj, U)), K.obj.nonvanishingLocus u =
        U ⊓ ⨅ i, (L i).obj.nonvanishingLocus (s i) := by
  classical
  suffices h : ∀ t : Finset ι, ∃ (m : ℕ) (_ : 0 < m) (K : InvertibleSheaf X)
      (_ : LineBundleClass.mk K = (∏ i ∈ t, a i) ^ m) (u : Γ(K.obj, U)),
      K.obj.nonvanishingLocus u = U ⊓ t.inf fun i ↦ (L i).obj.nonvanishingLocus (s i) by
    simpa only [Finset.inf_univ_eq_iInf] using h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu⟩ :=
      (mk_eq_one_iff_exists_nonvanishingLocus_eq_top (trivial X)).1 LineBundleClass.mk_trivial
    exact ⟨1, Nat.one_pos, trivial X, by simp,
      (trivial X).obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op u, by
        rw [Scheme.Modules.nonvanishingLocus_map, hu, Finset.inf_empty]⟩
  | insert i t hi ih =>
    obtain ⟨m, hm, K, hK, u, hu⟩ := ih
    obtain ⟨K', hK', u', hu'⟩ :=
      exists_nonvanishingLocus_eq_inf_of_mk_eq_pow (hn i) hm (hL i) hK (s i) u
    exact ⟨n i * m, Nat.mul_pos (hn i) hm, K', by rw [hK', Finset.prod_insert hi], u',
      by rw [hu', hu, Finset.inf_insert, inf_left_comm]⟩

/-- **Pullback of a product of sections of tensor powers.** For `g : T ⟶ S` and a line bundle `L`
on `S`, the comparison `g^* (L^{⊗(n + 1)}) ≅ (g^* L)^{⊗(n + 1)}` sends the pullback of the product
`e ⊗ x` of sections of `L` and `L^{⊗ n}`, a section of `L ⊗ L^{⊗ n} = L^{⊗(n + 1)}`, to the product
`g^* e ⊗ y`, where `y` is the comparison `g^* (L^{⊗ n}) ≅ (g^* L)^{⊗ n}` applied to `g^* x`. -/
theorem mapTensorPowIso_succ_hom_hom_app_pullbackSections_tmulRight {S T : Scheme.{u}}
    (g : T ⟶ S) (L : InvertibleSheaf S) (n : ℕ) (U : S.Opens) (e : Γ(L.obj, U))
    (x : Γ((TauCeti.tensorPow L n).obj, U)) :
    ((pullback g).mapTensorPowIso L (n + 1)).hom.hom.app (g ⁻¹ᵁ U)
        (g.pullbackSections _ U (Scheme.Modules.tmulRight L.obj x e)) =
      Scheme.Modules.tmulRight ((Scheme.Modules.pullback g).obj L.obj)
        (((pullback g).mapTensorPowIso L n).hom.hom.app (g ⁻¹ᵁ U) (g.pullbackSections _ U x))
        (g.pullbackSections _ U e) := by
  rw [Functor.mapTensorPowIso_succ_hom]
  have h := g.δ_app_pullbackSectionsLE_tmulRight L.obj (TauCeti.tensorPow L n).obj (g ⁻¹ᵁ U)
    le_rfl x e
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self,
    Scheme.Hom.pullbackSectionsLE_self] at h
  have hδ : (Functor.OplaxMonoidal.δ (pullback g) L (TauCeti.tensorPow L n)).hom.app (g ⁻¹ᵁ U)
        (g.pullbackSections _ U (Scheme.Modules.tmulRight L.obj x e)) =
      Scheme.Modules.tmulRight ((Scheme.Modules.pullback g).obj L.obj)
        (g.pullbackSections _ U x) (g.pullbackSections _ U e) := by
    rw [pullback_δ_hom, TauCeti.eqToHom_tensorHom_eqToHom]
    exact h
  exact (congrArg (fun y ↦ (((pullback g).obj L).obj ◁
    ((pullback g).mapTensorPowIso L n).hom.hom).app (g ⁻¹ᵁ U) y) hδ).trans
      (Scheme.Modules.whiskerLeft_app_tmulRight _ _ _ _)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
