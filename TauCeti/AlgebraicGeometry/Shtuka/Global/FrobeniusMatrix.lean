/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.NoLeg

/-!
# The Frobenius matrix of a shtuka without legs

Let `X` be a scheme over a finite field `k`, and consider global shtukas of rank `n` over `S` whose
modifications are defined on all of `S × X`, in particular shtukas without legs. If the last bundle
of such a shtuka is free, then the shtuka is described by one matrix `A ∈ GL_n(Γ(S × X, 𝒪))`: all
bundles become `𝒪^n`, all modifications identities, and the Frobenius isomorphism
`(Frob_S × id_X)^* 𝒪^n ≅ 𝒪^n` is given by `A`. Let `φ` be the action of `Frob_S × id_X` on
functions. The shtukas with matrices `A` and `A'` are isomorphic if and only if `g * A = A' * φ(g)`
for some `g ∈ GL_n(Γ(S × X, 𝒪))`. For this it suffices that the modifications are defined on large
enough opens, such that restriction of vector bundles to them is faithful. So the isomorphism
classes of shtukas without legs whose bundles are free are the `φ`-conjugacy classes in
`GL_n(Γ(S × X, 𝒪))`, and the shtuka with matrix `A` is trivial if and only if `A` is of the form
`g⁻¹ * φ(g)`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.ofMatrix`: the shtuka with Frobenius matrix `A`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.exists_iso_ofMatrix`: every shtuka with everywhere defined
  modifications and free last bundle has this form;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.nonempty_ofMatrix_iso_iff`: two of these shtukas are
  isomorphic if and only if their matrices are `φ`-conjugate;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.nonempty_ofMatrix_iso_trivial_iff`: the criterion for
  triviality;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.pullbackOfMatrixIso`: pullback of shtukas is pullback of
  matrices.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, Modular functions of one
  variable III, Lecture Notes in Math. 350 (1973), §4.1.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1.
-/

public section

open CategoryTheory Limits Matrix

universe w w' u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank pullbackFreeIso freeMatrixHom)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {I : Type w} {I' : Type w'} [Fintype I] [Fintype I'] {m : ℕ}
  {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin m} {x' : I' → (S' ⟶ Over.mk f')}

variable (ha c x) in
/-- The shtuka with **Frobenius matrix** `A`: all bundles are `𝒪^n`, all modifications are
identities, and the Frobenius isomorphism is the canonical isomorphism
`(Frob_S × id_X)^* 𝒪^n ≅ 𝒪^n` followed by the automorphism of `𝒪^n` with matrix `A`. -/
-- Exposed, since the type of the Frobenius isomorphism is computed from the bundles of the chain.
@[expose]
def ofMatrix (A : GL (Fin n) Γ(pullback S.hom f, ⊤)) : GlobalShtuka ha c n x :=
  mk (ModificationChain.trivial n (legsCompl c x)) (pullbackFreeIso _ (ULift.{u} (Fin n)) ≪≫
    (FixedRank.toFiniteLocallyFree _ n).mapIso
      (FixedRank.generalLinearGroupMulEquivAutFree _ n A).asIso)

@[simp] theorem ofMatrix_chain (A : GL (Fin n) Γ(pullback S.hom f, ⊤)) :
    (ofMatrix ha c x A).chain = ModificationChain.trivial n (legsCompl c x) := (rfl)

/-- The Frobenius isomorphism of the shtuka with Frobenius matrix `A`. -/
@[simp] theorem ofMatrix_frobeniusIso_hom (A : GL (Fin n) Γ(pullback S.hom f, ⊤)) :
    (ofMatrix ha c x A).frobeniusIso.hom = (pullbackFreeIso _ (ULift.{u} (Fin n))).hom ≫
      freeMatrixHom (A.val.submatrix ULift.down ULift.down) :=
  -- The bundles of the trivial chain are `𝒪^n` by definition.
  (congrArg Iso.hom (mk_frobeniusIso _ _)).trans (congrArg (_ ≫ ·)
    (FixedRank.generalLinearGroupMulEquivAutFree_apply_asIso_hom_hom A))

/-- The automorphism of `𝒪^n` with matrix `g` is compatible with the Frobenius isomorphisms with
matrices `A` and `A'` if and only if `g * A = A' * φ(g)`. -/
private theorem frobenius_comm_iff {A A' : GL (Fin n) Γ(pullback S.hom f, ⊤)}
    (g : GL (Fin n) Γ(pullback S.hom f, ⊤)) :
    (ofMatrix ha c x A).frobeniusIso.hom ≫
        freeMatrixHom (g.val.submatrix ULift.down.{u} ULift.down.{u}) =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
          (freeMatrixHom (g.val.submatrix ULift.down.{u} ULift.down.{u})) ≫
        (ofMatrix ha c x A').frobeniusIso.hom ↔
      g * A = A' * g.map (partialFrobeniusAppTop f S ha) := by
  have hinj : Function.Injective fun M : Matrix (Fin n) (Fin n) Γ(pullback S.hom f, ⊤) ↦
      freeMatrixHom (M.submatrix ULift.down.{u} ULift.down.{u}) := fun M M' h ↦ by
    replace h : M.submatrix ULift.down.{u} ULift.down.{u} = M'.submatrix ULift.down ULift.down :=
      FiniteLocallyFreeSheaf.freeMatrixHomEquiv.injective (by simpa using h)
    ext i j
    simpa only [Matrix.submatrix_apply] using congrFun₂ h ⟨i⟩ ⟨j⟩
  have hmul (M M' : Matrix (Fin n) (Fin n) Γ(pullback S.hom f, ⊤)) :
      freeMatrixHom (M'.submatrix ULift.down.{u} ULift.down.{u}) ≫
          freeMatrixHom (M.submatrix ULift.down.{u} ULift.down.{u}) =
        freeMatrixHom ((M * M').submatrix ULift.down.{u} ULift.down.{u}) :=
    (FiniteLocallyFreeSheaf.freeMatrixHom_mul _ _).symm.trans <| congrArg freeMatrixHom
      (Matrix.submatrix_mul_equiv M M' ULift.down.{u} Equiv.ulift.{u} ULift.down.{u})
  have h₁ := FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackFreeIso_hom
    (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
    (g.val.submatrix ULift.down.{u} ULift.down.{u})
  rw [partialFrobeniusAppTop_def, Units.ext_iff, ← hinj.eq_iff, ofMatrix_frobeniusIso_hom,
    ofMatrix_frobeniusIso_hom]
  refine Iff.trans ?_ (cancel_epi (pullbackFreeIso
    (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha) (ULift.{u} (Fin n))).hom)
  -- The composites are reassociated by `Eq.trans` and not by `rw`, since the bundles of the trivial
  -- chain are `𝒪^n` only by definition.
  refine Eq.congr ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hmul _ _))) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (hmul A'.val (g.val.map
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha).appTop.hom)))))

/-- A matrix `g` with `g * A = A' * φ(g)` defines an isomorphism from the shtuka with Frobenius
matrix `A` to that with Frobenius matrix `A'`. -/
def ofMatrixIso {A A' : GL (Fin n) Γ(pullback S.hom f, ⊤)} (g : GL (Fin n) Γ(pullback S.hom f, ⊤))
    (h : g * A = A' * g.map (partialFrobeniusAppTop f S ha)) :
    ofMatrix ha c x A ≅ ofMatrix ha c x A' :=
  -- The chain `ModificationChain.trivial n _` of `ofMatrix` is the constant chain of `𝒪^n`, by
  -- definition of `trivial` and `const`: all bundles are `𝒪^n` and all modifications identities.
  isoMk ((ModificationChain.const n _).mapIso
      (FixedRank.generalLinearGroupMulEquivAutFree _ n g).asIso) (by
    have hg := FixedRank.generalLinearGroupMulEquivAutFree_apply_asIso_hom_hom g
    -- The components of a morphism of constant chains are the given morphism, by definition.
    refine (congrArg (_ ≫ ·) hg).trans (((frobenius_comm_iff g).mpr h).trans ?_)
    exact congrArg (fun φ ↦ (FiniteLocallyFreeSheaf.pullback _).map φ ≫ _) hg.symm)

/-- The isomorphism defined by `g` acts on every bundle by the matrix `g`. -/
@[simp] theorem ofMatrixIso_hom_hom_hom_app {A A' : GL (Fin n) Γ(pullback S.hom f, ⊤)}
    (g : GL (Fin n) Γ(pullback S.hom f, ⊤))
    (h : g * A = A' * g.map (partialFrobeniusAppTop f S ha))
    (j : Fin (m + 1)) : (ofMatrixIso (c := c) (x := x) g h).hom.hom.hom.app j =
      freeMatrixHom (g.val.submatrix ULift.down ULift.down) :=
  -- The components of a morphism of constant chains are the given morphism, by definition.
  (congrArg (ModificationChain.Hom.app · j) (isoMk_hom_hom_hom _ _)).trans
    (FixedRank.generalLinearGroupMulEquivAutFree_apply_asIso_hom_hom g)

variable (ha c n x) in
/-- The shtuka with Frobenius matrix `1` is the trivial shtuka. It is the identity on bundles. -/
def ofMatrixOneIso : ofMatrix ha c x (1 : GL (Fin n) Γ(pullback S.hom f, ⊤)) ≅ trivial ha c n x :=
  isoMk (Iso.refl _) <| (Category.comp_id _).trans <| (ofMatrix_frobeniusIso_hom 1).trans <| by
    rw [trivial_frobeniusIso, Units.val_one, Matrix.submatrix_one _ ULift.down_injective,
      FiniteLocallyFreeSheaf.freeMatrixHom_one]
    -- Both sides are the canonical isomorphism `(Frob_S × id_X)^* 𝒪^n ≅ 𝒪^n` composed with an
    -- identity. The identities are removed by `Eq.trans` and not by `rw`, since the bundles of the
    -- trivial chain are `𝒪^n` only by definition.
    exact (Category.comp_id _).trans
      ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).symm

section

variable (j : Fin (m + 1))

/-- The isomorphism from the shtuka with Frobenius matrix `1` to the trivial shtuka is the identity
of `𝒪^n` on every bundle. -/
@[simp] theorem ofMatrixOneIso_hom_hom_hom_app :
    (ofMatrixOneIso ha c n x).hom.hom.hom.app j = 𝟙 _ :=
  -- The components of the identity of a chain are identities, by definition.
  congrArg (ModificationChain.Hom.app · j) (isoMk_hom_hom_hom _ _)

@[simp] theorem ofMatrixOneIso_inv_hom_hom_app :
    (ofMatrixOneIso ha c n x).inv.hom.hom.app j = 𝟙 _ :=
  -- As in `ofMatrixOneIso_hom_hom_hom_app`.
  congrArg (ModificationChain.Hom.app · j) (isoMk_inv_hom_hom _ _)

end

/-- The inverse of the isomorphism defined by `g` acts on every bundle by the matrix `g⁻¹`. -/
@[simp] theorem ofMatrixIso_inv_hom_hom_app {A A' : GL (Fin n) Γ(pullback S.hom f, ⊤)}
    (g : GL (Fin n) Γ(pullback S.hom f, ⊤))
    (h : g * A = A' * g.map (partialFrobeniusAppTop f S ha))
    (j : Fin (m + 1)) : (ofMatrixIso (c := c) (x := x) g h).inv.hom.hom.app j =
      freeMatrixHom ((g⁻¹).val.submatrix ULift.down ULift.down) :=
  -- As in `ofMatrixIso_hom_hom_hom_app`.
  (congrArg (ModificationChain.Hom.app · j) (isoMk_inv_hom_hom _ _)).trans
    (FixedRank.generalLinearGroupMulEquivAutFree_apply_asIso_inv_hom g)

/-- **Shtukas and `φ`-conjugacy.** If the modifications are defined on large enough opens, for
instance if there are no legs, the shtukas with Frobenius matrices `A` and `A'` are isomorphic if
and only if `g * A = A' * φ(g)` for some invertible matrix `g` of functions on `S × X`. -/
theorem nonempty_ofMatrix_iso_iff
    (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (legsCompl c x j).ι).Faithful)
    {A A' : GL (Fin n) Γ(pullback S.hom f, ⊤)} :
    Nonempty (ofMatrix ha c x A ≅ ofMatrix ha c x A') ↔
      ∃ g : GL (Fin n) Γ(pullback S.hom f, ⊤),
        g * A = A' * g.map (partialFrobeniusAppTop f S ha) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨ofMatrixIso g hg⟩⟩
  obtain ⟨g, hg⟩ := FixedRank.exists_freeMatrixHom_eq_hom ((forget _ _ _ _ ⋙
    ModificationChain.bundleFunctor n _ 0 ⋙ FixedRank.toFiniteLocallyFree _ n).mapIso e)
  -- As in `ofMatrixIso`, the chain of `ofMatrix` is the constant chain of `𝒪^n`, by definition.
  have h₀ : e.hom.hom.hom.app (Fin.last m) = e.hom.hom.hom.app 0 :=
    ModificationChain.app_eq_app_of_const (E := FixedRank.free _ n) (F := FixedRank.free _ n) hU
      e.hom.hom.hom _ _
  have h := frobeniusIso_hom_app_last e.hom
  rw [h₀] at h
  refine ⟨g, (frobenius_comm_iff (c := c) (x := x) g).mp ?_⟩
  rw [hg]
  -- `bundleFunctor` sends a morphism of chains to its component, by definition.
  exact h

/-- If the modifications are defined on large enough opens, for instance if there are no legs, the
shtuka with Frobenius matrix `A` is trivial if and only if `g * A = φ(g)` for some invertible matrix
`g` of functions on `S × X`. -/
theorem nonempty_ofMatrix_iso_trivial_iff
    (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (legsCompl c x j).ι).Faithful)
    {A : GL (Fin n) Γ(pullback S.hom f, ⊤)} :
    Nonempty (ofMatrix ha c x A ≅ trivial ha c n x) ↔
      ∃ g : GL (Fin n) Γ(pullback S.hom f, ⊤), g * A = g.map (partialFrobeniusAppTop f S ha) := by
  rw [← ((Iso.refl _).isoCongr (ofMatrixOneIso ha c n x)).nonempty_congr,
    nonempty_ofMatrix_iso_iff hU]
  simp only [one_mul]

/-- The pullback of the shtuka with Frobenius matrix `A` along `Φ` is the shtuka whose Frobenius
matrix is the pullback of `A`. On bundles this is the identification of the pullback of `𝒪^n` with
`𝒪^n`. -/
def pullbackOfMatrixIso (Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f)
    (hΦ : partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha ≫ Φ =
      Φ ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
    (h : ∀ j, legsCompl c' x' j ≤ Φ ⁻¹ᵁ legsCompl c x j)
    (A : GL (Fin n) Γ(Limits.pullback S.hom f, ⊤)) :
    (GlobalShtuka.pullback Φ hΦ h).obj (ofMatrix ha c x A) ≅
      ofMatrix ha c' x' (A.map Φ.appTop.hom) :=
  isoMk (ModificationChain.trivialIsoPullback Φ h).symm (by
    rw [pullback_obj_frobeniusIso, Iso.symm_hom,
      ModificationChain.trivialIsoPullback_inv_app, ModificationChain.trivialIsoPullback_inv_app,
      ofMatrix_frobeniusIso_hom]
    -- Write `F` and `F'` for the partial Frobenius of `S × X` and of `S' × X'`, and `c_ψ` for the
    -- canonical isomorphism `ψ^* 𝒪^n ≅ 𝒪^n`. Let `A'` be the matrix of the pullbacks along `Φ` of
    -- the entries of `A`. The Frobenius of the pullback is the comparison
    -- `F'^* Φ^* 𝒪^n ≅ Φ^* F^* 𝒪^n` followed by `Φ^* (c_F ≫ A)`, and the claim is that composing it
    -- with `c_Φ` gives `F'^* c_Φ ≫ c_F' ≫ A'`. This follows in three steps:
    -- `Φ^* (c_F ≫ A) = Φ^* c_F ≫ Φ^* A` (`h₃`), `Φ^* A ≫ c_Φ = c_Φ ≫ A'` (`h₁`), and the comparison
    -- followed by `Φ^* c_F ≫ c_Φ` is `F'^* c_Φ ≫ c_F'` (`h₂`).
    -- The composites are reassociated by `Eq.trans` and not by `rw`, since the bundles of the
    -- trivial chain and of its pullback are `𝒪^n` and `Φ^* 𝒪^n` only by definition.
    have h₁ := FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackFreeIso_hom Φ
      (A.val.submatrix ULift.down.{u} ULift.down.{u})
    have h₂ :=
      FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_hom_app_free_comp_map_pullbackFreeIso_hom
        ⟨hΦ⟩ (ULift.{u} (Fin n))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))))
    have h₃ := (congrArg (FiniteLocallyFreeSheaf.pullback Φ).map
      (ofMatrix_frobeniusIso_hom (ha := ha) (c := c) (x := x) A)).trans
        ((FiniteLocallyFreeSheaf.pullback Φ).map_comp _ _)
    refine (congrArg (· ≫ _) h₃).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm))

section

variable (Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f)
  (hΦ : partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha ≫ Φ =
    Φ ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
  (h : ∀ j, legsCompl c' x' j ≤ Φ ⁻¹ᵁ legsCompl c x j)
  (A : GL (Fin n) Γ(Limits.pullback S.hom f, ⊤)) (j : Fin (m + 1))

@[simp] theorem pullbackOfMatrixIso_hom_hom_hom_app :
    (pullbackOfMatrixIso Φ hΦ h A).hom.hom.hom.app j = (pullbackFreeIso Φ _).hom :=
  -- The isomorphism is built from `e.symm`, for `e` the isomorphism `trivialIsoPullback Φ h` of
  -- chains, and `e.symm.hom` is `e.inv` by definition.
  (congrArg (ModificationChain.Hom.app · j) (isoMk_hom_hom_hom _ _)).trans
    (ModificationChain.trivialIsoPullback_inv_app Φ h j)

@[simp] theorem pullbackOfMatrixIso_inv_hom_hom_app :
    (pullbackOfMatrixIso Φ hΦ h A).inv.hom.hom.app j = (pullbackFreeIso Φ _).inv :=
  -- As in `pullbackOfMatrixIso_hom_hom_hom_app`.
  (congrArg (ModificationChain.Hom.app · j) (isoMk_inv_hom_hom _ _)).trans
    (ModificationChain.trivialIsoPullback_hom_app Φ h j)

end

/-- If the modifications are defined everywhere and the last bundle is free, a shtuka is isomorphic
to the shtuka of a Frobenius matrix. -/
theorem exists_iso_ofMatrix (hU : ∀ j, legsCompl c x j = ⊤) (E : GlobalShtuka ha c n x)
    (e : E.chain.bundle (Fin.last m) ≅ FixedRank.free _ n) :
    ∃ A : GL (Fin n) Γ(pullback S.hom f, ⊤), Nonempty (E ≅ ofMatrix ha c x A) := by
  obtain ⟨e₀, -⟩ := ModificationChain.exists_const_iso_of_eq_top hU E.chain
  -- As in `ofMatrixIso`, the trivial chain is the constant chain of `𝒪^n`, by definition.
  let e₁ : E.chain ≅ ModificationChain.trivial n (legsCompl c x) :=
    e₀.symm ≪≫ (ModificationChain.const n _).mapIso e
  let b (j : Fin (m + 1)) := (ModificationChain.bundleFunctor n _ j ⋙
    FixedRank.toFiniteLocallyFree _ n).mapIso e₁
  obtain ⟨A, hA⟩ := FixedRank.exists_freeMatrixHom_eq_hom ((pullbackFreeIso _ _).symm ≪≫
    (FiniteLocallyFreeSheaf.pullback _).mapIso (b 0).symm ≪≫ E.frobeniusIso ≪≫ b (Fin.last m))
  refine ⟨A, ⟨isoMk e₁ ?_⟩⟩
  rw [ofMatrix_frobeniusIso_hom, hA]
  have h : (FiniteLocallyFreeSheaf.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map (b 0).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (b 0).inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  -- By `hA` the right-hand side is `F^* b₀ ≫ c ≫ c⁻¹ ≫ F^* b₀⁻¹ ≫ (Frobenius of E) ≫ bₘ`, for `F`
  -- the partial Frobenius, `c` the canonical isomorphism `F^* 𝒪^n ≅ 𝒪^n` and `b j` the
  -- trivialization of the `j`-th bundle. Cancel `c`, then `F^* b₀` by `h`. This is done by
  -- `Eq.trans` and not by `rw`, since the bundles of the trivial chain are `𝒪^n` only by
  -- definition.
  refine Eq.symm ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
