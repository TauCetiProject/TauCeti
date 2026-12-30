/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Codiscrete
public import TauCeti.CategoryTheory.Groupoid.Action

/-!
# Actions of the pair groupoid are trivialisations

The pair groupoid of a type `M` is `CategoryTheory.Codiscrete M`, with exactly one arrow between
any two points. An action of it on a map `p : X → M` therefore identifies any two fibres of `p` in
exactly one way, and these identifications are coherent: transport from `m` to `n` and then to `k`
is transport from `m` to `k` (`TauCeti.GroupoidAction.fiberMap_fiberMap_codiscrete`).

For a point `m₀ : M`, moving every point to the fibre over `m₀` is a bijection

`X ≃ M × p⁻¹(m₀)`, `x ↦ (p x, (m₀, p x) · x)`, with inverse `(m, y) ↦ (m, m₀) · y`,

over `M` (`TauCeti.GroupoidAction.equivProdFiber`), where `(n, m)` is the arrow from `m` to `n`.
Conversely the pair groupoid acts on `M × F → M` by `(n, m) · (m, f) = (n, f)`
(`TauCeti.GroupoidAction.instCodiscreteProd`), and the bijection above is equivariant
(`TauCeti.GroupoidAction.isEquivariant_equivProdFiber`). Hence the actions of the pair groupoid on
`p` are the same as the trivialisations `X ≃ M × p⁻¹(m₀)` over `M` which are the identity on the
fibre over `m₀` (`TauCeti.GroupoidAction.codiscreteEquivTrivialization`).

The smooth version is in `TauCeti.Geometry.Manifold.Groupoid.PairAction`.

## Main definitions

* `TauCeti.GroupoidAction.instCodiscreteProd`: the action of the pair groupoid of `M` on
  `M × F → M`.
* `TauCeti.GroupoidAction.equivProdFiber`: the trivialisation of the anchor of an action of the
  pair groupoid.
* `TauCeti.GroupoidAction.codiscreteEquivTrivialization`: actions of the pair groupoid on `p`
  correspond to normalised trivialisations of `p`.

## Main results

* `TauCeti.GroupoidAction.isEquivariant_equivProdFiber`: the trivialisation is equivariant.
* `TauCeti.GroupoidAction.IsEquivariant.apply_codiscreteProd`: the equivariant maps of products
  `M × F → M × F'` are the maps `(m, f) ↦ (m, g f)`.
* `TauCeti.GroupoidAction.IsEquivariant.equivProdFiber_comp`: the trivialisation is natural: an
  equivariant map becomes the map of fibres over `m₀`.
* `TauCeti.GroupoidAction.act_eq_equivProdFiber_symm`: the action is recovered from its
  trivialisation.
* `TauCeti.GroupoidAction.equivProdFiber_prod`: the trivialisation of the action on `M × F → M` is
  the identity, up to the identification of the fibre over `m₀` with `F`.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.6 (groupoid actions).
-/

public section

noncomputable section

universe u w

open CategoryTheory

namespace TauCeti.GroupoidAction

/-! ### The action on a product -/

/-- The pair groupoid of `M` acts on the first projection `M × F → M` by moving the base point: the
arrow from `m` to `n` sends `(m, f)` to `(n, f)`. -/
instance instCodiscreteProd (M : Type u) (F : Type w) :
    GroupoidAction (Codiscrete M) (fun q : M × F ↦ Codiscrete.mk q.1) where
  act a q _ := (a.right.as, q.2)
  p_act _ _ _ := rfl
  act_unit _ := rfl
  act_comp a b _ _ hab := by rw [Quiver.Total.comp_right a b hab]

/-- An arrow of the pair groupoid acts on `M × F` by replacing the base point by its target. -/
@[simp]
theorem act_codiscreteProd {M : Type u} {F : Type w} (a : Quiver.Total (Codiscrete M))
    (q : M × F) (h : a.left = Codiscrete.mk q.1) :
    act (p := fun q : M × F ↦ Codiscrete.mk q.1) a q h = (a.right.as, q.2) :=
  (rfl)

/-- A map `g : F → F'` gives the equivariant map `(m, f) ↦ (m, g f)` of the products over `M`. -/
theorem isEquivariant_prodMap {M : Type u} {F F' : Type*} (g : F → F') :
    IsEquivariant (fun q : M × F ↦ Codiscrete.mk q.1) (fun q : M × F' ↦ Codiscrete.mk q.1)
      (Prod.map id g) where
  p_comp _ := rfl
  map_act a q h := by
    rw [act_codiscreteProd, act_codiscreteProd]
    rfl

/-- **Equivariant maps of products are products of maps.** An equivariant map `φ : M × F → M × F'`
of the products over `M` is `(m, f) ↦ (m, g f)`, where `g f` is the second component of
`φ (m₀, f)` for any `m₀ : M`. -/
theorem IsEquivariant.apply_codiscreteProd {M : Type u} {F F' : Type*} {φ : M × F → M × F'}
    (hφ : IsEquivariant (fun q : M × F ↦ Codiscrete.mk q.1) (fun q : M × F' ↦ Codiscrete.mk q.1) φ)
    (m₀ : M) (q : M × F) : φ q = (q.1, (φ (m₀, q.2)).2) := by
  have h := hφ.map_act ⟨Codiscrete.mk m₀, Codiscrete.mk q.1, ⟨⟩⟩ (m₀, q.2) rfl
  rwa [act_codiscreteProd, act_codiscreteProd] at h

/-! ### Coherent identifications of the fibres -/

variable {M : Type u} {X : Type w} {p : X → Codiscrete M} [GroupoidAction (Codiscrete M) p]

/-- **The fibres are identified coherently.** For an action of the pair groupoid, transport from
`m` to `n` and then to `k` is transport from `m` to `k`. -/
theorem fiberMap_fiberMap_codiscrete {m n k : Codiscrete M} (f : m ⟶ n) (g : n ⟶ k) (h : m ⟶ k)
    (x : {x : X // p x = m}) : fiberMap g (fiberMap f x) = fiberMap h x := by
  rw [← fiberMap_comp, Subsingleton.elim (f ≫ g) h]

/-- For an action of the pair groupoid, transport from a fibre to itself is the identity. -/
@[simp]
theorem fiberMap_codiscrete_self {m : Codiscrete M} (f : m ⟶ m) (x : {x : X // p x = m}) :
    fiberMap f x = x := by
  rw [Codiscrete.eq_id f, fiberMap_id]

/-! ### The trivialisation -/

variable (p) in
/-- **An action of the pair groupoid trivialises its anchor.** For an action of the pair groupoid
of `M` on `p : X → M` and a point `m₀ : M`, the bijection `x ↦ (p x, (m₀, p x) · x)` from `X` to
`M × p⁻¹(m₀)`, with inverse `(m, y) ↦ (m, m₀) · y`. It decomposes `X` into the fibres of `p` and
transports each of them to the fibre over `m₀`. -/
def equivProdFiber (m₀ : M) : X ≃ M × {x : X // p x = Codiscrete.mk m₀} :=
  (Equiv.sigmaFiberEquiv p).symm.trans <|
    (Equiv.sigmaEquivProdOfEquiv fun m ↦ fiberEquiv (default : m ⟶ Codiscrete.mk m₀)).trans <|
      codiscreteEquiv.prodCongr (Equiv.refl _)

variable (m₀ : M)

/-- The trivialisation lies over `M`. -/
@[simp]
theorem equivProdFiber_apply_fst (x : X) : (equivProdFiber p m₀ x).1 = (p x).as :=
  (rfl)

/-- The fibre component of the trivialisation at `x` is `(m₀, p x) · x`. -/
@[simp]
theorem coe_equivProdFiber_apply_snd (x : X) :
    ((equivProdFiber p m₀ x).2 : X) = act ⟨p x, Codiscrete.mk m₀, default⟩ x rfl :=
  (congrArg Subtype.val (fiberEquiv_apply _ _)).trans (coe_fiberMap _ _)

/-- The inverse of the trivialisation sends `(m, y)` to `(m, m₀) · y`. -/
@[simp]
theorem equivProdFiber_symm_apply (q : M × {x : X // p x = Codiscrete.mk m₀}) :
    (equivProdFiber p m₀).symm q =
      act ⟨Codiscrete.mk m₀, Codiscrete.mk q.1, default⟩ q.2.val q.2.property.symm := by
  refine (congrArg Subtype.val (fiberEquiv_symm_apply (p := p)
    (default : Codiscrete.mk q.1 ⟶ Codiscrete.mk m₀) q.2)).trans ?_
  rw [Subsingleton.elim (inv _) default, coe_fiberMap]

/-- The trivialisation, on a point of the fibre over `n`, transports it to the fibre over `m₀`. -/
theorem equivProdFiber_coe {n : Codiscrete M} (y : {x : X // p x = n}) :
    equivProdFiber p m₀ y = (n.as, fiberMap default y) := by
  obtain ⟨y, rfl⟩ := y
  exact Prod.ext rfl (fiberEquiv_apply _ _)

/-- The trivialisation is the identity on the fibre over the base point `m₀`. -/
@[simp]
theorem equivProdFiber_coe_self (y : {x : X // p x = Codiscrete.mk m₀}) :
    equivProdFiber p m₀ y = (m₀, y) :=
  (equivProdFiber_coe m₀ y).trans (Prod.ext rfl (fiberMap_codiscrete_self _ y))

/-- **The trivialisation is equivariant** for the action of the pair groupoid on the product
`M × p⁻¹(m₀) → M`. -/
theorem isEquivariant_equivProdFiber :
    IsEquivariant p (fun q : M × {x : X // p x = Codiscrete.mk m₀} ↦ Codiscrete.mk q.1)
      (equivProdFiber p m₀) where
  p_comp _ := rfl
  map_act a x h := by
    obtain ⟨m, n, f⟩ := a
    dsimp only at h
    subst h
    -- Read `f · x` as the transport of `x`, seen in its own fibre, to the fibre over `n`.
    refine (congrArg (equivProdFiber p m₀) (coe_fiberMap f ⟨x, rfl⟩).symm).trans ?_
    rw [equivProdFiber_coe, act_codiscreteProd, fiberMap_fiberMap_codiscrete f default default]
    exact Prod.ext rfl (congrArg Prod.snd (equivProdFiber_coe m₀ ⟨x, rfl⟩)).symm

/-- **The trivialisation is natural**: in the trivialisations, an equivariant map `φ` is the map
`(m, y) ↦ (m, φ y)` of `φ` on the fibres over `m₀`. -/
theorem IsEquivariant.equivProdFiber_comp {Y : Type*} {p' : Y → Codiscrete M}
    [GroupoidAction (Codiscrete M) p'] {φ : X → Y} (hφ : IsEquivariant p p' φ) (x : X) :
    equivProdFiber p' m₀ (φ x) =
      ((equivProdFiber p m₀ x).1, hφ.fiberRestrict _ (equivProdFiber p m₀ x).2) := by
  refine Prod.ext (congrArg Codiscrete.as (hφ.p_comp x)) (Subtype.ext ?_)
  rw [coe_equivProdFiber_apply_snd, IsEquivariant.coe_fiberRestrict, coe_equivProdFiber_apply_snd,
    hφ.map_act]
  exact act_congr (by rw [hφ.p_comp x]) rfl _ _

/-- **An action of the pair groupoid is recovered from its trivialisation**: in the coordinates
`M × p⁻¹(m₀)` an arrow replaces the base point by its target. -/
theorem act_eq_equivProdFiber_symm (a : Quiver.Total (Codiscrete M)) (x : X) (h : a.left = p x) :
    act a x h = (equivProdFiber p m₀).symm (a.right.as, (equivProdFiber p m₀ x).2) :=
  (Equiv.eq_symm_apply _).2 <|
    ((isEquivariant_equivProdFiber m₀).map_act a x h).trans (act_codiscreteProd _ _ _)

/-- The trivialisation of the action of the pair groupoid on `M × F → M` is the identity, up to the
identification `f ↦ (m₀, f)` of `F` with the fibre over `m₀`. -/
@[simp]
theorem equivProdFiber_prod {F : Type w} (q : M × F) :
    equivProdFiber (fun q : M × F ↦ Codiscrete.mk q.1) m₀ q = (q.1, ⟨(m₀, q.2), rfl⟩) :=
  Prod.ext rfl <| Subtype.ext <|
    (coe_equivProdFiber_apply_snd m₀ q).trans (act_codiscreteProd _ _ _)

omit [GroupoidAction (Codiscrete M) p] in
variable (p) in
/-- **Actions of the pair groupoid are trivialisations.** For `p : X → M` and a point `m₀ : M`,
the actions of the pair groupoid of `M` on `p` correspond to the bijections `X ≃ M × p⁻¹(m₀)`
over `M` which are the identity on the fibre over `m₀`. An action corresponds to
`x ↦ (p x, (m₀, p x) · x)`, and a bijection `e` to the action in which an arrow with target `n`
sends `x` to `e⁻¹ (n, (e x).2)`. -/
def codiscreteEquivTrivialization :
    GroupoidAction (Codiscrete M) p ≃
      {e : X ≃ M × {x : X // p x = Codiscrete.mk m₀} //
        (∀ x, (e x).1 = (p x).as) ∧
          ∀ y : {x : X // p x = Codiscrete.mk m₀}, e y = (m₀, y)} where
  toFun _ := ⟨equivProdFiber p m₀, equivProdFiber_apply_fst m₀, equivProdFiber_coe_self m₀⟩
  invFun e := ofEquiv (p := fun q : M × {x : X // p x = Codiscrete.mk m₀} ↦ Codiscrete.mk q.1)
    e.val fun x ↦ congrArg Codiscrete.mk (e.property.1 x)
  left_inv _ := GroupoidAction.ext <| funext fun a ↦ funext fun x ↦ funext fun h ↦ by
    rw [act_ofEquiv, act_codiscreteProd, ← act_eq_equivProdFiber_symm m₀ a x h]
  right_inv e := by
    obtain ⟨e, he, he₀⟩ := e
    let := ofEquiv (p := fun q : M × {x : X // p x = Codiscrete.mk m₀} ↦ Codiscrete.mk q.1)
      e fun x ↦ congrArg Codiscrete.mk (he x)
    refine Subtype.ext <| Equiv.ext fun x ↦ Prod.ext (he x).symm <| Subtype.ext ?_
    -- Both sides are the point of the fibre over `m₀` with coordinates `(m₀, (e x).2)`.
    refine (coe_equivProdFiber_apply_snd m₀ x).trans ?_
    rw [act_ofEquiv, act_codiscreteProd]
    exact e.symm_apply_eq.2 (he₀ (e x).2).symm

/-- The trivialisation corresponding to an action of the pair groupoid. -/
@[simp]
theorem coe_codiscreteEquivTrivialization_apply :
    (codiscreteEquivTrivialization p m₀ ‹_› : X ≃ M × {x : X // p x = Codiscrete.mk m₀}) =
      equivProdFiber p m₀ :=
  (rfl)

omit [GroupoidAction (Codiscrete M) p] in
/-- In the action corresponding to a trivialisation `e`, an arrow with target `n` sends `x` to
`e⁻¹ (n, (e x).2)`. -/
@[simp]
theorem act_codiscreteEquivTrivialization_symm
    (e : {e : X ≃ M × {x : X // p x = Codiscrete.mk m₀} //
      (∀ x, (e x).1 = (p x).as) ∧ ∀ y : {x : X // p x = Codiscrete.mk m₀}, e y = (m₀, y)})
    (a : Quiver.Total (Codiscrete M)) (x : X) (h : a.left = p x) :
    letI := (codiscreteEquivTrivialization p m₀).symm e
    act a x h = e.val.symm (a.right.as, (e.val x).2) :=
  (act_ofEquiv (p := fun q : M × {x : X // p x = Codiscrete.mk m₀} ↦ Codiscrete.mk q.1) e.val
    (fun x ↦ congrArg Codiscrete.mk (e.property.1 x)) a x h).trans
      (congrArg e.val.symm (act_codiscreteProd _ _ _))

end TauCeti.GroupoidAction
