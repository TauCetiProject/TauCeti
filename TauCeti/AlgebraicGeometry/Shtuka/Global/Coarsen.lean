/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Coarsen
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Merging consecutive blocks of legs of a global shtuka

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m ≅ (Frob_S × id_X)^* E₀` be a global shtuka of rank `n` whose legs are
ordered in `m` blocks by `c : I → Fin m`. Choose indices `0 = s 0 ≤ s 1 ≤ ⋯ ≤ s m' = m`. Merging
the blocks `s j ≤ l < s (j + 1)` into a single block `j` and forgetting the intermediate bundles
gives the global shtuka

`E_{s 0} ⤳ E_{s 1} ⤳ ⋯ ⤳ E_{s m'} ≅ (Frob_S × id_X)^* E_{s 0}`

with `m'` blocks of legs (`TauCeti.AlgebraicGeometry.GlobalShtuka.coarsen`). Its modifications are
the composites of those of `E`, and its Frobenius isomorphism is that of `E`, since `E_{s 0} = E₀`
and `E_{s m'} = E_m`. This is the morphism from the shtukas with an ordered partition of the legs to
the shtukas with a coarser ordered partition. Over the locus where legs of different merged blocks
are disjoint the morphism is an isomorphism, and over the diagonals it is the analogue of the
convolution morphism of affine Grassmannians; it relates the iterated presentations of the moduli of
shtukas.

The coarse partition `d` and the legs `y` of the result are only required to keep the merged
modifications defined, as for `TauCeti.AlgebraicGeometry.GlobalShtuka.restrict`. If the legs are
unchanged, a partition `d` for which each leg in a block `l` of `c` lies in the block `j` of `d`
with `s j ≤ l < s (j + 1)` qualifies
(`TauCeti.AlgebraicGeometry.legsCompl_le_legsCompl_of_mem_block`).

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.coarsen`: merging consecutive blocks of legs, as a
  functor;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.coarsenIdIso`: merging no blocks only changes the legs;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.coarsenCompIso`: merging blocks in two steps is merging
  them in one step, so the comparisons of the presentations for three partitions are compatible;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.coarsenBaseChangeIso`: merging blocks commutes with base
  change.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1 and the paragraph after Definition 2.14.
-/

public section

open CategoryTheory Limits

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank frobeniusTwist frobeniusBaseChangeIso)

noncomputable section

variable {B X : Scheme.{u}} {f : X ⟶ B} {I : Type w} [Fintype I] {J : Type w'} [Fintype J]
  {m m' : ℕ}

/-- If the block `c i` of every leg with `d i = j` lies between `s j` and `s (j + 1)`, then the
complement of the legs in the block `j` of `d` is contained in the complement of the legs in each
block `l` of `c` with `s j ≤ l < s (j + 1)`. This is the condition for merging the blocks of `c`
into those of `d` with unchanged legs. -/
lemma legsCompl_le_legsCompl_of_mem_block {c : I → Fin m} {d : I → Fin m'} {T : Over B}
    (x : I → (T ⟶ Over.mk f)) (s : Fin (m' + 1) →o Fin (m + 1))
    (hcd : ∀ i, s (d i).castSucc ≤ (c i).castSucc ∧ (c i).castSucc < s (d i).succ)
    (j : Fin m') (l : Fin m) (h₁ : s j.castSucc ≤ l.castSucc) (h₂ : l.castSucc < s j.succ) :
    legsCompl d x j ≤ legsCompl c x l := by
  refine fun z hz ↦ mem_legsCompl_iff_notMem_support.mpr fun i hi ↦
    mem_legsCompl_iff_notMem_support.mp hz i ?_
  subst hi
  -- The intervals `[s j, s (j + 1))` for distinct `j` are disjoint.
  refine le_antisymm (not_lt.mp fun h ↦ ?_) (not_lt.mp fun h ↦ ?_)
  · exact (h₂.trans_le (s.monotone (Fin.castSucc_lt_iff_succ_le.mp h))).not_ge (hcd i).1
  · exact ((hcd i).2.trans_le (s.monotone (Fin.castSucc_lt_iff_succ_le.mp h))).not_ge h₁

namespace GlobalShtuka

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' : Over (Spec (.of k))}
  {I : Type w} [Fintype I] {J : Type w'} [Fintype J] {m m' m'' : ℕ}
  {ha : Nat.card k = p ^ a} {n : ℕ}
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {d : J → Fin m'} {y : J → (S ⟶ Over.mk f)}

section FrobeniusIsoOfEq

variable {i₀ i₁ : Fin (m + 1)} (h₀ : i₀ = 0) (h₁ : i₁ = Fin.last m)

/-- The Frobenius isomorphism `(Frob_S × id_X)^* E₀ ≅ E_m` of a global shtuka, with `E₀` and `E_m`
written as `E_{i₀}` and `E_{i₁}` for indices `i₀ = 0` and `i₁ = m`. -/
def frobeniusIsoOfEq (E : GlobalShtuka ha c n x) :
    (frobeniusTwist f S ha).obj (E.chain.bundle i₀).obj ≅ (E.chain.bundle i₁).obj :=
  (frobeniusTwist f S ha).mapIso (eqToIso (congrArg (fun i ↦ (E.chain.bundle i).obj) h₀)) ≪≫
    E.frobeniusIso ≪≫ eqToIso (congrArg (fun i ↦ (E.chain.bundle i).obj) h₁.symm)

/-- For the indices `0` and `m` themselves, `frobeniusIsoOfEq` is the Frobenius isomorphism. -/
@[simp]
theorem frobeniusIsoOfEq_rfl (E : GlobalShtuka ha c n x) :
    E.frobeniusIsoOfEq rfl rfl = E.frobeniusIso := by
  simp [frobeniusIsoOfEq]

/-- Morphisms of global shtukas commute with the transported Frobenius isomorphisms. This is
`frobeniusIso_hom_app_last` for indices equal to `0` and `m`. -/
@[reassoc]
theorem frobeniusIsoOfEq_hom_naturality {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    (frobeniusTwist f S ha).map (φ.hom.hom.app i₀) ≫ (F.frobeniusIsoOfEq h₀ h₁).hom =
      (E.frobeniusIsoOfEq h₀ h₁).hom ≫ φ.hom.hom.app i₁ := by
  subst h₀ h₁
  simp [frobeniusIso_hom_app_last]

/-- The transported Frobenius isomorphism of a base change is the base change of the transported
Frobenius isomorphism. This is `baseChange_obj_frobeniusIso` for indices equal to `0` and `m`. -/
theorem baseChange_obj_frobeniusIsoOfEq {I' : Type*} [Fintype I'] {c' : I' → Fin m}
    {x' : I' → (S' ⟶ Over.mk f)} (φ : S' ⟶ S)
    (hb : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
    (E : GlobalShtuka ha c n x) :
    ((baseChange φ hb).obj E).frobeniusIsoOfEq h₀ h₁ =
      (frobeniusBaseChangeIso f ha φ).app (E.chain.bundle i₀).obj ≪≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).mapIso
          (E.frobeniusIsoOfEq h₀ h₁) := by
  subst h₀ h₁
  rw [frobeniusIsoOfEq_rfl, frobeniusIsoOfEq_rfl, baseChange_obj_frobeniusIso]

end FrobeniusIsoOfEq

section Coarsen

variable (s : Fin (m' + 1) →o Fin (m + 1)) (hs₀ : s 0 = 0) (hsₗ : s (Fin.last m') = Fin.last m)
  (h : ∀ (j : Fin m') (l : Fin m), s j.castSucc ≤ l.castSucc → l.castSucc < s j.succ →
    legsCompl d y j ≤ legsCompl c x l)

/-- **Merging consecutive blocks of legs.** For indices `0 = s 0 ≤ s 1 ≤ ⋯ ≤ s m' = m`, a global
shtuka `E₀ ⤳ ⋯ ⤳ E_m` whose legs are in the blocks given by `c` gives the global shtuka
`E_{s 0} ⤳ ⋯ ⤳ E_{s m'}` with legs `y` in the blocks given by `d`: the intermediate bundles
`E_l` with `s j < l < s (j + 1)` are forgotten, the modifications are composed, and the Frobenius
isomorphism is kept. This requires the merged modifications to be defined away from the new legs,
that is, `legsCompl d y j ≤ legsCompl c x l` for `s j ≤ l < s (j + 1)`. -/
@[expose]
def coarsen : GlobalShtuka ha c n x ⥤ GlobalShtuka ha d n y :=
  lift (forget ha c n x ⋙ ModificationChain.coarsen s h)
    (NatIso.ofComponents (fun E ↦ E.frobeniusIsoOfEq hs₀ hsₗ)
      fun φ ↦ frobeniusIsoOfEq_hom_naturality hs₀ hsₗ φ)

@[simp] theorem coarsen_obj_chain (E : GlobalShtuka ha c n x) :
    ((coarsen s hs₀ hsₗ h).obj E).chain = (ModificationChain.coarsen s h).obj E.chain := (rfl)

/-- The Frobenius isomorphism of the merged shtuka is that of `E`, as `E_{s 0} = E₀` and
`E_{s m'} = E_m`. -/
@[simp] theorem coarsen_obj_frobeniusIso (E : GlobalShtuka ha c n x) :
    ((coarsen s hs₀ hsₗ h).obj E).frobeniusIso = E.frobeniusIsoOfEq hs₀ hsₗ :=
  lift_obj_frobeniusIso _ _ E

/-- The transported Frobenius isomorphism of the merged shtuka is a transported Frobenius
isomorphism of `E`. -/
theorem coarsen_obj_frobeniusIsoOfEq {j₀ j₁ : Fin (m' + 1)} (h₀ : j₀ = 0) (h₁ : j₁ = Fin.last m')
    (E : GlobalShtuka ha c n x) :
    ((coarsen s hs₀ hsₗ h).obj E).frobeniusIsoOfEq h₀ h₁ =
      E.frobeniusIsoOfEq (i₀ := s j₀) (i₁ := s j₁) (by rw [h₀, hs₀]) (by rw [h₁, hsₗ]) := by
  subst h₀ h₁
  rw [frobeniusIsoOfEq_rfl, coarsen_obj_frobeniusIso]

@[simp] theorem coarsen_map_hom_hom {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    ((coarsen s hs₀ hsₗ h).map φ).hom.hom = (ModificationChain.coarsen s h).map φ.hom.hom := (rfl)

/-- Merging no blocks only changes the legs: coarsening along the identity is
`TauCeti.AlgebraicGeometry.GlobalShtuka.restrict`. -/
def coarsenIdIso {c' : I → Fin m} {x' : I → (S ⟶ Over.mk f)}
    (h : ∀ (j : Fin m) (l : Fin m), j.castSucc ≤ l.castSucc → l.castSucc < j.succ →
      legsCompl c' x' j ≤ legsCompl c x l) :
    coarsen (ha := ha) (n := n) OrderHom.id rfl rfl h ≅
      restrict fun j ↦ h j j le_rfl j.castSucc_lt_succ :=
  natIsoMk (Functor.isoWhiskerLeft (forget ha c n x) (ModificationChain.coarsenIdIso h))
    -- The components are identities, and the indices `OrderHom.id 0` and `OrderHom.id m` are `0`
    -- and `m` by definition.
    fun E ↦ by
    refine (congrArg (·.hom ≫ _) (coarsen_obj_frobeniusIso OrderHom.id rfl rfl h E)).trans ?_
    rw [restrict_obj_frobeniusIso]
    exact (congrArg (·.hom ≫ _) (frobeniusIsoOfEq_rfl E)).trans
      (Functor.comp_eq_map_comp_of_eq_id _ _
        (ModificationChain.coarsenIdIso_hom_app_app h _ 0)
        (ModificationChain.coarsenIdIso_hom_app_app h _ (Fin.last m)))

@[simp] theorem coarsenIdIso_hom_app_hom_hom {c' : I → Fin m} {x' : I → (S ⟶ Over.mk f)}
    (h : ∀ (j : Fin m) (l : Fin m), j.castSucc ≤ l.castSucc → l.castSucc < j.succ →
      legsCompl c' x' j ≤ legsCompl c x l) (E : GlobalShtuka ha c n x) :
    ((coarsenIdIso h).hom.app E).hom.hom = (ModificationChain.coarsenIdIso h).hom.app E.chain :=
  natIsoMk_hom_app_hom_hom _ _ E

@[simp] theorem coarsenIdIso_inv_app_hom_hom {c' : I → Fin m} {x' : I → (S ⟶ Over.mk f)}
    (h : ∀ (j : Fin m) (l : Fin m), j.castSucc ≤ l.castSucc → l.castSucc < j.succ →
      legsCompl c' x' j ≤ legsCompl c x l) (E : GlobalShtuka ha c n x) :
    ((coarsenIdIso h).inv.app E).hom.hom = (ModificationChain.coarsenIdIso h).inv.app E.chain :=
  natIsoMk_inv_app_hom_hom _ _ E

variable {I'' : Type*} [Fintype I''] {e : I'' → Fin m''} {z : I'' → (S ⟶ Over.mk f)}
  (s' : Fin (m'' + 1) →o Fin (m' + 1)) (hs₀' : s' 0 = 0) (hsₗ' : s' (Fin.last m'') = Fin.last m')
  (h' : ∀ (j : Fin m'') (i : Fin m'), s' j.castSucc ≤ i.castSucc → i.castSucc < s' j.succ →
    legsCompl e z j ≤ legsCompl d y i)

/-- **Merging blocks in two steps is merging them in one step**, along the composite of the index
maps. This is the compatibility of the comparisons between the presentations of shtukas for three
successively coarser partitions of the legs. -/
def coarsenCompIso :
    coarsen (ha := ha) (n := n) s hs₀ hsₗ h ⋙ coarsen s' hs₀' hsₗ' h' ≅
      coarsen (s.comp s') (by simp [hs₀', hs₀]) (by simp [hsₗ', hsₗ])
        fun j l h₁ h₂ ↦ Fin.le_of_forall_le_of_monotone s.monotone h (h' j) l h₁ h₂ :=
  natIsoMk (Functor.isoWhiskerLeft (forget ha c n x)
    (ModificationChain.coarsenCompIso s h s' h'))
    -- The components are identities, and the indices `(s.comp s') 0` and `s (s' 0)` agree by
    -- definition, as do those at `m''`.
    fun E ↦ by
    refine (congrArg (·.hom ≫ _) ((coarsen_obj_frobeniusIso s' hs₀' hsₗ' h' _).trans
      (coarsen_obj_frobeniusIsoOfEq s hs₀ hsₗ h hs₀' hsₗ' E))).trans ?_
    rw [coarsen_obj_frobeniusIso]
    exact (Functor.comp_eq_map_comp_of_eq_id _ _
        (ModificationChain.coarsenCompIso_hom_app_app s h s' h' _ 0)
        (ModificationChain.coarsenCompIso_hom_app_app s h s' h' _ (Fin.last m'')))

@[simp] theorem coarsenCompIso_hom_app_hom_hom (E : GlobalShtuka ha c n x) :
    ((coarsenCompIso s hs₀ hsₗ h s' hs₀' hsₗ' h').hom.app E).hom.hom =
      (ModificationChain.coarsenCompIso s h s' h').hom.app E.chain :=
  natIsoMk_hom_app_hom_hom _ _ E

@[simp] theorem coarsenCompIso_inv_app_hom_hom (E : GlobalShtuka ha c n x) :
    ((coarsenCompIso s hs₀ hsₗ h s' hs₀' hsₗ' h').inv.app E).hom.hom =
      (ModificationChain.coarsenCompIso s h s' h').inv.app E.chain :=
  natIsoMk_inv_app_hom_hom _ _ E

end Coarsen

section BaseChange

variable {I' : Type*} [Fintype I'] {J' : Type*} [Fintype J']
  {c' : I' → Fin m} {x' : I' → (S' ⟶ Over.mk f)} {d' : J' → Fin m'} {y' : J' → (S' ⟶ Over.mk f)}
  (s : Fin (m' + 1) →o Fin (m + 1)) (hs₀ : s 0 = 0) (hsₗ : s (Fin.last m') = Fin.last m)
  (h : ∀ (j : Fin m') (l : Fin m), s j.castSucc ≤ l.castSucc → l.castSucc < s j.succ →
    legsCompl d y j ≤ legsCompl c x l)
  (φ : S' ⟶ S) (hb : ∀ l, legsCompl c' x' l ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x l)
  (hb' : ∀ j, legsCompl d' y' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl d y j)
  (h' : ∀ (j : Fin m') (l : Fin m), s j.castSucc ≤ l.castSucc → l.castSucc < s j.succ →
    legsCompl d' y' j ≤ legsCompl c' x' l)

/-- **Merging blocks of legs commutes with base change** along `φ : S' ⟶ S`. The bundles of both
shtukas are the pullbacks of the `E_{s j}`, so the components are identities. -/
def coarsenBaseChangeIso :
    coarsen (ha := ha) (n := n) s hs₀ hsₗ h ⋙ baseChange φ hb' ≅
      baseChange φ hb ⋙ coarsen s hs₀ hsₗ h' :=
  natIsoMk (Functor.isoWhiskerLeft (forget ha c n x)
    (ModificationChain.coarsenPullbackIso s h (baseChangeMap f φ) hb hb' h'))
    -- The components are identities, and both Frobenius isomorphisms are the base change of
    -- `E.frobeniusIsoOfEq hs₀ hsₗ`, as the bundles of the merged shtuka are by definition the
    -- `E_{s j}`.
    fun E ↦ by
    simp only [Functor.comp_obj, coarsen_obj_frobeniusIso, baseChange_obj_frobeniusIso]
    exact (congrArg (· ≫ _)
      (congrArg Iso.hom (baseChange_obj_frobeniusIsoOfEq hs₀ hsₗ φ hb E)).symm).trans
      (Functor.comp_eq_map_comp_of_eq_id _ _
        (ModificationChain.coarsenPullbackIso_hom_app_app s h _ hb hb' h' _ 0)
        (ModificationChain.coarsenPullbackIso_hom_app_app s h _ hb hb' h' _ (Fin.last m')))

@[simp] theorem coarsenBaseChangeIso_hom_app_hom_hom (E : GlobalShtuka ha c n x) :
    ((coarsenBaseChangeIso s hs₀ hsₗ h φ hb hb' h').hom.app E).hom.hom =
      (ModificationChain.coarsenPullbackIso s h (baseChangeMap f φ) hb hb' h').hom.app E.chain :=
  natIsoMk_hom_app_hom_hom _ _ E

@[simp] theorem coarsenBaseChangeIso_inv_app_hom_hom (E : GlobalShtuka ha c n x) :
    ((coarsenBaseChangeIso s hs₀ hsₗ h φ hb hb' h').inv.app E).hom.hom =
      (ModificationChain.coarsenPullbackIso s h (baseChangeMap f φ) hb hb' h').inv.app E.chain :=
  natIsoMk_inv_app_hom_hom _ _ E

end BaseChange

end GlobalShtuka

end

end TauCeti.AlgebraicGeometry
