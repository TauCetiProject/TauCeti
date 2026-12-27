/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Generators
import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Nakayama
import TauCeti.RingTheory.Localization.Away.ResidueField

/-!
# Chains of modules are locally isomorphic to the standard chain

Let `(B, V, O_B, 𝓛)` be an EL datum over a henselian discrete valuation ring `O`, let `R` be an
`O`-algebra, and let `Λ ↦ M_Λ` be a chain of modules of type `𝓛` over `R`. By definition the
individual modules `M_Λ` and the cokernels of `M_Λ' → M_Λ`, for adjacent lattices `Λ' ⊂ Λ`, are
locally on `Spec R` isomorphic to those of the standard chain `Λ ↦ R ⊗ Λ`, by isomorphisms which
need not be related for different `Λ`. This file proves the theorem of Rapoport and Zink that the
chain as a whole, with its transition maps and periodicity isomorphisms, is locally on `Spec R`
isomorphic to the standard chain. Conversely this property implies the local conditions.

The theorem is proved for EL data whose order `O_B` has a uniformizer. This holds when `O` is
complete and `B` is a division algebra, for example for `B = K`, where the statement is about chains
of lattices for the group `GL(V)`, and for the quaternion algebra of the Drinfeld case.

## The proof

Let `𝔪` be the maximal ideal of `O` and `p` a prime of `R`. After a localization the isomorphisms
for the finitely many lattices in one period exist over `R`.

* If `𝔪` maps into `p`, the projective generators `Q_L` of the standard chain are used. The map from
  `Q_L` to the cokernel of `M_L' → M_L` given by the local conditions lifts to `Q_L → M_L`, and
  these lifts extend to a homomorphism from the standard chain to `M`. By Nakayama's lemma it is
  surjective after inverting an element of `1 + 𝔪 R`, which does not lie in `p`. A surjection
  between finitely generated modules which are isomorphic is an isomorphism.
* Otherwise a nonzero element of `𝔪` is invertible after a localization. Then all transition maps
  are bijective, and the chain is determined by the single module `M_Λ₀`.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.isLocallyStandard_iff`: a periodic system is a chain of modules
  exactly when it is locally isomorphic to the standard system.
* `TauCeti.ELDatum.PeriodicSystem.isLocallyStandard_iff_of_isDomain`: the same for a division
  algebra `B` over a complete discretely valued field, without a condition on the order.
* `TauCeti.ELDatum.ModuleChain.exists_iso_standard`: chains of modules are locally isomorphic to the
  standard chain.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Theorem 3.11 and
  Proposition A.4.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4.
-/

public section

open IsLocalRing TauCeti.IntegralOrder TensorProduct

universe u v w w'

namespace TauCeti.ELDatum

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}

namespace PeriodicSystem

variable {R : Type u} [CommRing R] [Algebra O R]

section Lift

variable {P : PeriodicSystem.{u, w} D R} {Λ' Λ : D.Lattice} {hΛ : Λ' ≤ Λ}
  (e : (P.quotient hΛ).Equiv ((D.latticeSystem.quotient hΛ).baseChange R))

/-- An isomorphism of cokernels is linear over `O_B`, on classes of elements of `M_Λ`. -/
private theorem equiv_mk_action (a : D.order) (x : P.obj Λ) :
    e (Submodule.Quotient.mk (P.action Λ a x)) =
      (D.latticeSystem.quotient hΛ).baseChange R a (e (Submodule.Quotient.mk x)) := by
  rw [← P.rep_apply, ← Subrepresentation.quotient_apply_quotientMk]
  simpa only [Representation.Equiv.coe_toIntertwiningMap] using
    e.toIntertwiningMap.isIntertwining _ _ a _

/-- Let `v : Q → Λ` be a map from a projective `O_B`-module. The induced map from `Q` to the
cokernel of `M_Λ' → M_Λ`, which is identified with `R ⊗ (Λ / Λ')`, lifts to a map `Q → M_Λ`. -/
private theorem exists_lift {Q : Type*} [AddCommGroup Q] [Module D.order Q]
    [Module.Projective D.order Q] (v : Q →+ D.latticeSystem.obj Λ)
    (hv : ∀ (a : D.order) q, v (a • q) = D.latticeSystem.action Λ a (v q)) :
    ∃ m : Q →+ P.obj Λ, (∀ (a : D.order) q, m (a • q) = P.action Λ a (m q)) ∧
      ∀ q, e (Submodule.Quotient.mk (m q)) = 1 ⊗ₜ Submodule.Quotient.mk (v q) := by
  -- `O_B` acts on `M_Λ` through `P.action Λ`, so `a • x` is `P.action Λ a x` by definition
  let := Module.compHom (P.obj Λ) (P.action Λ)
  -- the fibre product of `M_Λ` and `Q` over `R ⊗ (Λ / Λ')`
  let G : Submodule D.order (P.obj Λ × Q) :=
    { carrier := {x | e (Submodule.Quotient.mk x.1) = 1 ⊗ₜ Submodule.Quotient.mk (v x.2)}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add,
          Submodule.Quotient.mk_add, TensorProduct.tmul_add] at hx hy ⊢
        rw [hx, hy]
      smul_mem' := fun a x hx ↦ by
        refine (equiv_mk_action e a x.1).trans ?_
        rw [Set.mem_ofPred_eq] at hx
        rw [hx, Representation.baseChange_apply, LinearMap.baseChange_tmul,
          Subrepresentation.quotient_apply_quotientMk, rep_apply, Prod.smul_snd, hv] }
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.snd _ _ Q ∘ₗ G.subtype)
    LinearMap.id fun q ↦ by
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _
        (e.symm (1 ⊗ₜ Submodule.Quotient.mk (v q)))
      exact ⟨⟨(x, q), (congrArg e hx).trans (e.apply_symm_apply _)⟩, rfl⟩
  refine ⟨(LinearMap.fst _ _ Q ∘ₗ G.subtype ∘ₗ s).toAddMonoidHom, fun a q ↦ ?_, fun q ↦ ?_⟩
  · exact map_smul (LinearMap.fst _ _ Q ∘ₗ G.subtype ∘ₗ s) a q
  · -- membership of `s q` in `G` is by definition the equation in the carrier of `G`
    refine (s q).property.trans ?_
    have hq : (s q).val.2 = q := LinearMap.congr_fun hs q
    rw [hq]

/-- A homomorphism from the standard system to `M` which lifts the given isomorphism of cokernels,
on elements `v q` which generate `Λ / Λ'`, has a range which generates the cokernel of
`M_Λ' → M_Λ`. -/
private theorem exists_eq_add_transition {Q : Type*} (v : Q → D.latticeSystem.obj Λ)
    (hv : ∀ x : D.latticeSystem.obj Λ, ∃ q x', x = v q + D.latticeSystem.transition hΛ x')
    (m : Q → P.obj Λ)
    (hm : ∀ q, e (Submodule.Quotient.mk (m q)) = 1 ⊗ₜ Submodule.Quotient.mk (v q))
    (f : (D.standard R).Hom P) (hf : ∀ q, f.hom Λ (1 ⊗ₜ[O] v q) = m q) (x : P.obj Λ) :
    ∃ y x', x = f.hom Λ y + P.transition hΛ x' := by
  -- `f` induces the identity on the cokernels, which are identified by `e`. The equations below are
  -- composed, not rewritten, because `(D.standard R).obj Λ` is `R ⊗[O] Λ` by definition only
  -- (`baseChange_obj`).
  let F : R ⊗[O] D.latticeSystem.obj Λ →ₗ[R] R ⊗[O] (D.latticeSystem.obj Λ ⧸ _) :=
    e.toLinearMap ∘ₗ (P.transition hΛ).range.toSubmodule.mkQ ∘ₗ (f.hom Λ).toLinearMap
  have key : F =
      (Submodule.mkQ (D.latticeSystem.transition hΛ).range.toSubmodule).baseChange R := by
    ext z
    obtain ⟨q, x', rfl⟩ := hv z
    have h : f.hom Λ (1 ⊗ₜ[O] D.latticeSystem.transition hΛ x') =
        P.transition hΛ (f.hom Λ' (1 ⊗ₜ[O] x')) :=
      (congrArg (f.hom Λ) (D.latticeSystem.baseChange_transition_tmul R hΛ 1 x').symm).trans
        (f.hom_transition hΛ _)
    have h₁ : F (1 ⊗ₜ v q) = 1 ⊗ₜ Submodule.Quotient.mk (v q) :=
      (congrArg (fun y ↦ e (Submodule.Quotient.mk y)) (hf q)).trans (hm q)
    have h₂ : F (1 ⊗ₜ D.latticeSystem.transition hΛ x') = 0 :=
      (congrArg (fun y ↦ e (Submodule.Quotient.mk y)) h).trans <|
        (congrArg e ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩)).trans (map_zero e)
    have h₃ : Submodule.mkQ (D.latticeSystem.transition hΛ).range.toSubmodule
        (D.latticeSystem.transition hΛ x') = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨x', rfl⟩
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.coe_restrictScalars,
      TensorProduct.curry_apply, map_add, h₁, h₂, LinearMap.baseChange_tmul,
      h₃, TensorProduct.tmul_zero, add_zero, Submodule.mkQ_apply]
  obtain ⟨y, hy⟩ := LinearMap.baseChange_surjective R
    (Submodule.mkQ_surjective (D.latticeSystem.transition hΛ).range.toSubmodule)
    (e (Submodule.Quotient.mk x))
  obtain ⟨x', hx'⟩ := (Submodule.Quotient.eq _).1 <| e.injective <|
    hy.symm.trans (LinearMap.congr_fun key y).symm
  exact ⟨y, x', eq_add_of_sub_eq' hx'.symm⟩

end Lift

section Global

/-- A surjective homomorphism between periodic systems of finitely generated modules which are
isomorphic for each `Λ` is an isomorphism. -/
private noncomputable def isoOfSurjective {P : PeriodicSystem.{u, w} D R}
    {Q : PeriodicSystem.{u, w'} D R}
    [∀ Λ, Module.Finite R (P.obj Λ)] (f : P.Hom Q) (hf : ∀ Λ, Function.Surjective (f.hom Λ))
    (e : ∀ Λ, Nonempty (Q.obj Λ ≃ₗ[R] P.obj Λ)) : P.Iso Q :=
  .ofBijective f fun Λ ↦ by
    obtain ⟨e⟩ := e Λ
    have := Module.Finite.equiv e.symm
    simpa using OrzechProperty.bijective_of_surjective_of_injective e.symm.toLinearMap
      (f.hom Λ).toLinearMap (by simpa using e.symm.injective) (by simpa using hf Λ)

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [HenselianRing O (maximalIdeal O)] {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)
  (P : PeriodicSystem.{u, w} D R) (Λ₀ : D.Lattice)

omit [HenselianRing O (maximalIdeal O)] in
include hϖ in
/-- If the modules `M_Λ` are isomorphic to `R ⊗ Λ` for `Λ` in one period, they are for all `Λ`. -/
private theorem nonempty_linearEquiv_standard
    (h : ∀ Λ ∈ Set.Icc (ϖ • Λ₀) Λ₀, Nonempty ((P.rep Λ).Equiv ((D.standard R).rep Λ)))
    (Λ : D.Lattice) : Nonempty (P.obj Λ ≃ₗ[R] (D.standard R).obj Λ) := by
  obtain ⟨k, hk⟩ := Lattice.exists_zpow_smul_mem_Icc hϖ Λ₀ Λ
  obtain ⟨e⟩ := h _ hk
  exact ⟨(P.periodicity _ Λ).trans (e.toLinearEquiv.trans ((D.standard R).periodicity _ Λ).symm)⟩

include hϖ in
/-- **The homomorphism from the standard system.** If the local conditions for a chain of modules
hold over `R` itself for the lattices in one period, there is a homomorphism from the standard
system to `M` whose range contains `r M_Λ` for all `Λ`, for some `r ∈ 1 + 𝔪 R`. -/
private theorem exists_hom_forall_smul_mem_range
    (h : ∀ Λ ∈ Set.Icc (ϖ • Λ₀) Λ₀, Nonempty ((P.rep Λ).Equiv ((D.standard R).rep Λ)))
    (h' : ∀ {Λ' Λ : D.Lattice} (hΛ : Λ' ⋖ Λ), Λ ∈ Set.Ioc (ϖ • Λ₀) Λ₀ → Nonempty
      ((P.quotient hΛ.le).Equiv ((D.latticeSystem.quotient hΛ.le).baseChange R))) :
    ∃ f : (D.standard R).Hom P, ∃ r : R, r - 1 ∈ (maximalIdeal O).map (algebraMap O R) ∧
      ∀ Λ m, ∃ x, f.hom Λ x = r • m := by
  obtain ⟨G⟩ := nonempty_generators hϖ Λ₀
  have hL (L : Set.Ioc (ϖ • Λ₀) Λ₀) : ∃ Λ', Λ' ⋖ L.val :=
    (exists_le_covBy_of_lt L.property.1).imp fun _ h ↦ h.2
  choose Λ' hcov using hL
  let e (L) := (h' (hcov L) L.property).some
  have hm (L) : ∃ m : G.obj L →+ P.obj L, (∀ a q, m (a • q) = P.action L a (m q)) ∧
      ∀ q, e L (Submodule.Quotient.mk (m q)) = 1 ⊗ₜ Submodule.Quotient.mk (G.toLattice L q) :=
    exists_lift (e L) (G.toLattice L) (G.toLattice_smul L)
  choose m hm_action hm using hm
  obtain ⟨f, hf⟩ := G.exists_hom P m hm_action
  have (Λ : D.Lattice) : Module.Finite R (P.obj Λ) :=
    (nonempty_linearEquiv_standard hϖ P Λ₀ h Λ).elim fun e ↦ .equiv e.symm
  obtain ⟨r, hr, hr'⟩ := P.exists_sub_one_mem_forall_smul_mem hϖ
    (fun Λ ↦ LinearMap.range (f.hom Λ).toLinearMap) (fun b Λ Λ' h ↦ by
      rintro _ ⟨x, rfl⟩
      rw [Representation.IntertwiningMap.toLinearMap_apply, ← f.hom_map b h x]
      exact LinearMap.mem_range_self (f.hom Λ').toLinearMap _) Λ₀ fun {M L} hML hL x ↦ by
        obtain rfl := hML.unique_left (hcov ⟨L, hL⟩)
        obtain ⟨y, x', hx⟩ := exists_eq_add_transition (e ⟨L, hL⟩) (G.toLattice ⟨L, hL⟩)
          (G.exists_eq_toLattice_add ⟨L, hL⟩ hML) (m ⟨L, hL⟩) (hm ⟨L, hL⟩) f (hf ⟨L, hL⟩) x
        exact ⟨_, LinearMap.mem_range_self (f.hom L).toLinearMap y, x', hx⟩
  exact ⟨f, r, hr, fun Λ m ↦ by simpa using hr' Λ m⟩

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [HenselianRing O (maximalIdeal O)] in
/-- A homomorphism from the standard system to `M` whose range contains `r M` becomes an isomorphism
when `r` is inverted. -/
private theorem nonempty_iso_standard_of_isUnit {P : PeriodicSystem.{u, w} D R}
    (e : ∀ Λ, Nonempty (P.obj Λ ≃ₗ[R] (D.standard R).obj Λ)) (f : (D.standard R).Hom P) {r : R}
    (hf : ∀ Λ m, ∃ x, f.hom Λ x = r • m) (S : Type v) [CommRing S] [Algebra O S] [Algebra R S]
    [IsScalarTower O R S] (hr : IsUnit (algebraMap R S r)) :
    Nonempty ((P.baseChange S).Iso (D.standard S)) := by
  -- By definition the modules of an extension of scalars are the tensor products `S ⊗[R] _`, and
  -- the maps between them are the extensions of scalars (`baseChange_obj`, `Hom.baseChange_hom`).
  -- The equations below are composed, not rewritten, because `y` has the first type and the
  -- tensors have the second one.
  have hsurj (Λ : D.Lattice) : Function.Surjective ((f.baseChange S).hom Λ) := by
    refine (LinearMap.range_eq_top (f := ((f.baseChange S).hom Λ).toLinearMap)).1
      (eq_top_iff.2 fun y _ ↦ ?_)
    induction y using TensorProduct.inductionOn with
    | tmul s m =>
      obtain ⟨x, hx⟩ := hf Λ m
      obtain ⟨u, hu⟩ := hr
      refine ⟨((↑u⁻¹ : S) * s) ⊗ₜ[R] x, ?_⟩
      refine ((f.hom Λ).baseChange_tmul S _ x).trans ?_
      rw [hx, ← TensorProduct.smul_tmul, Algebra.smul_def, ← hu, Units.mul_inv_cancel_left]
    | add y z hy hz => exact add_mem (hy trivial) (hz trivial)
  exact ⟨(isoOfSurjective (f.baseChange S) hsurj fun Λ ↦
    (e Λ).map fun e ↦ e.baseChange R S _ _).symm.trans (D.latticeSystem.baseChangeTowerIso R S)⟩

omit [HenselianRing O (maximalIdeal O)] in
include hϖ in
/-- If an element of the maximal ideal of `O` is invertible in `R`, a homomorphism of periodic
systems over `R` which is bijective at one lattice is bijective at all lattices. -/
private theorem bijective_of_isUnit {P : PeriodicSystem.{u, w} D R}
    {Q : PeriodicSystem.{u, w'} D R} {c : O} (hc : c ∈ maximalIdeal O)
    (hcu : IsUnit (algebraMap O R c)) (f : Q.Hom P)
    (h₀ : Function.Bijective (f.hom Λ₀)) (Λ : D.Lattice) : Function.Bijective (f.hom Λ) := by
  obtain ⟨n, hn⟩ := Lattice.exists_pow_smul_le hϖ Λ₀ Λ
  have h₁ : Function.Bijective (f.hom (ϖ ^ n • Λ₀)) := by
    refine (Function.Bijective.of_comp_iff _ (Q.periodicity (ϖ ^ n) Λ₀).bijective).1 ?_
    convert (P.periodicity (ϖ ^ n) Λ₀).bijective.comp h₀ using 1
    exact funext fun x ↦ f.hom_periodicity _ _ x
  refine (Function.Bijective.of_comp_iff _ (Q.transition_bijective_of_isUnit hc hcu hn)).1 ?_
  convert (P.transition_bijective_of_isUnit hc hcu hn).comp h₁ using 1
  exact funext fun x ↦ f.hom_transition _ x

include hϖ in
/-- If an element of the maximal ideal of `O` is invertible in `R`, a periodic system over `R` is
isomorphic to the standard one as soon as `M_Λ₀` is isomorphic to `R ⊗ Λ₀`. -/
private theorem nonempty_iso_standard_of_isUnit_algebraMap {c : O}
    (hc : c ∈ maximalIdeal O) (hcu : IsUnit (algebraMap O R c))
    (g : (P.rep Λ₀).Equiv ((D.standard R).rep Λ₀)) : Nonempty (P.Iso (D.standard R)) := by
  obtain ⟨G⟩ := nonempty_generators hϖ Λ₀
  let t (L : Set.Ioc (ϖ • Λ₀) Λ₀) := LinearEquiv.ofBijective (P.transition L.property.2).toLinearMap
    (P.transition_bijective_of_isUnit hc hcu L.property.2)
  -- `(D.standard R).obj Λ₀` is `R ⊗[O] Λ₀` by definition (`baseChange_obj`), and `ι x` is `1 ⊗ₜ x`
  let ι : D.latticeSystem.obj Λ₀ →+ (D.standard R).obj Λ₀ :=
    (TensorProduct.mk O R (D.latticeSystem.obj Λ₀) 1).toAddMonoidHom
  let m (L : Set.Ioc (ϖ • Λ₀) Λ₀) : G.obj L →+ P.obj L :=
    (t L).symm.toAddMonoidHom.comp <| g.symm.toLinearMap.toAddMonoidHom.comp <|
      ι.comp ((D.latticeSystem.transition L.property.2).toLinearMap.toAddMonoidHom.comp
        (G.toLattice L))
  have ht (L) (x) : t L x = P.transition L.property.2 x := by simp [t]
  have hmt (L) (q) : t L (m L q) =
      g.symm (ι (D.latticeSystem.transition L.property.2 (G.toLattice L q))) := by
    simp [m]
  obtain ⟨f, hf⟩ := G.exists_hom P m fun L a q ↦ (t L).injective <| by
    have h1 (a : D.order) (x) : t L (P.action L a x) = P.action Λ₀ a (t L x) := by
      rw [ht, ht, P.transition_action]
    have h2 (a : D.order) (x) : ι (D.latticeSystem.action Λ₀ a x) =
        (D.standard R).action Λ₀ a (ι x) := by
      rw [baseChange_action]
      exact (LinearMap.baseChange_tmul ..).symm
    have h3 (a : D.order) (x) : g.symm ((D.standard R).action Λ₀ a x) =
        P.action Λ₀ a (g.symm x) := by
      simpa only [rep_apply, Representation.Equiv.coe_toIntertwiningMap] using
        g.symm.toIntertwiningMap.isIntertwining _ _ a x
    rw [hmt, h1, hmt, G.toLattice_smul, transition_action, h2, h3]
  -- `f` agrees with the inverse of `g` on the images of the generators, hence everywhere
  have hadd : (f.hom Λ₀).toLinearMap.toAddMonoidHom.comp ι =
      g.symm.toLinearMap.toAddMonoidHom.comp ι := by
    refine G.addMonoidHom_ext fun L q ↦ ?_
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      Representation.IntertwiningMap.toLinearMap_apply, Representation.Equiv.coe_toIntertwiningMap]
    rw [← hmt]
    refine (congrArg (f.hom Λ₀) (D.latticeSystem.baseChange_transition_tmul R _ 1 _).symm).trans ?_
    exact (f.hom_transition L.property.2 _).trans (congrArg (P.transition _) (hf L q))
  have hfg : (f.hom Λ₀).toLinearMap = g.symm.toLinearMap :=
    -- the composites in `hadd` have the values at `ι x = 1 ⊗ₜ x` by definition
    baseChange_linearMap_ext fun x ↦ DFunLike.congr_fun hadd x
  have hfg' : ⇑(f.hom Λ₀) = g.symm := by
    ext x
    simpa using LinearMap.congr_fun hfg x
  have h₀ : Function.Bijective (f.hom Λ₀) := hfg' ▸ g.symm.bijective
  exact ⟨(Iso.ofBijective f (bijective_of_isUnit hϖ Λ₀ hc hcu f h₀)).symm⟩

end Global

section Local

variable {R : Type u} [CommRing R] [Algebra O R]

/-- An isomorphism `M_Λ ≃ R ⊗ Λ` over `R[1 / s]` exists over every `R`-algebra where `s` is
invertible. -/
private theorem nonempty_equiv_standard {P : PeriodicSystem.{u, w} D R} {Λ : D.Lattice} {s : R}
    (h : Nonempty (((P.rep Λ).baseChange (Localization.Away s)).Equiv
      (((D.latticeSystem.rep Λ).baseChange R).baseChange (Localization.Away s))))
    (S : Type v) [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S]
    (hs : IsUnit (algebraMap R S s)) :
    Nonempty (((P.baseChange S).rep Λ).Equiv ((D.standard S).rep Λ)) :=
  -- The two representations are `(P.rep Λ).baseChange S` and `(D.latticeSystem.rep Λ).baseChange S`
  -- by definition (`baseChange_rep`). This cannot be rewritten, since the modules change as well.
  (Representation.nonempty_equiv_baseChange_of_isUnit h S hs).map
    fun e ↦ e.trans (Representation.baseChangeTowerEquiv _)

/-- The analogue of `nonempty_equiv_standard` for the cokernel of `M_Λ' → M_Λ`. -/
private theorem nonempty_equiv_quotient {P : PeriodicSystem.{u, w} D R} {Λ' Λ : D.Lattice}
    {hΛ : Λ' ≤ Λ} {s : R}
    (h : Nonempty (((P.quotient hΛ).baseChange (Localization.Away s)).Equiv
      (((D.latticeSystem.quotient hΛ).baseChange R).baseChange (Localization.Away s))))
    (S : Type v) [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S]
    (hs : IsUnit (algebraMap R S s)) :
    Nonempty (((P.baseChange S).quotient hΛ).Equiv
      ((D.latticeSystem.quotient hΛ).baseChange S)) :=
  (Representation.nonempty_equiv_baseChange_of_isUnit h S hs).map
    fun e ↦ (P.quotientBaseChangeEquiv S hΛ).trans (e.trans (Representation.baseChangeTowerEquiv _))

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [HenselianRing O (maximalIdeal O)] {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)

include hϖ in
/-- The main theorem at a prime of `R` which does not contain the image of `𝔪`. -/
private theorem exists_iso_standard_of_notMem {P : PeriodicSystem.{u, w} D R}
    (hP : P.IsLocallyStandard) (p : PrimeSpectrum R) {c : O} (hc : c ∈ maximalIdeal O)
    (hcp : algebraMap O R c ∉ p.asIdeal) :
    ∃ f ∉ p.asIdeal, Nonempty ((P.baseChange (Localization.Away f)).Iso
      (D.standard (Localization.Away f))) := by
  obtain ⟨Λ₀⟩ := (inferInstance : Nonempty D.Lattice)
  obtain ⟨s, hs, h⟩ := Representation.isLocallyIsomorphic_iff.1 (hP.isLocallyIsomorphic_rep Λ₀) p
  refine ⟨s * algebraMap O R c, p.isPrime.mul_notMem hs hcp, ?_⟩
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (s * algebraMap O R c)) (s * algebraMap O R c)
  rw [map_mul] at hu
  obtain ⟨g⟩ := nonempty_equiv_standard h _ (isUnit_of_mul_isUnit_left hu)
  refine nonempty_iso_standard_of_isUnit_algebraMap hϖ _ Λ₀ hc ?_ g
  rw [IsScalarTower.algebraMap_apply O R]
  exact isUnit_of_mul_isUnit_right hu

omit [HenselianRing O (maximalIdeal O)] in
/-- The local conditions for a chain of modules hold simultaneously for all lattices in one period,
in a basic open neighbourhood of a given prime. -/
private theorem exists_notMem_forall_nonempty {P : PeriodicSystem.{u, w} D R}
    (hP : P.IsLocallyStandard) (p : PrimeSpectrum R) (Λ₀ : D.Lattice) :
    ∃ s ∉ p.asIdeal, (∀ Λ ∈ Set.Icc (ϖ • Λ₀) Λ₀,
      Nonempty (((P.baseChange (Localization.Away s)).rep Λ).Equiv
        ((D.standard (Localization.Away s)).rep Λ))) ∧
      ∀ {Λ' Λ : D.Lattice} (hΛ : Λ' ⋖ Λ), Λ ∈ Set.Ioc (ϖ • Λ₀) Λ₀ →
        Nonempty (((P.baseChange (Localization.Away s)).quotient hΛ.le).Equiv
          ((D.latticeSystem.quotient hΛ.le).baseChange (Localization.Away s))) := by
  choose a ha hae using fun Λ ↦
    Representation.isLocallyIsomorphic_iff.1 (hP.isLocallyIsomorphic_rep Λ) p
  have hq (Λ : D.Lattice) : ∃ b ∉ p.asIdeal, ∀ {Λ'} (hΛ : Λ' ⋖ Λ), Nonempty
      (((P.quotient hΛ.le).baseChange (Localization.Away b)).Equiv
        (((D.latticeSystem.quotient hΛ.le).baseChange R).baseChange (Localization.Away b))) := by
    by_cases h : ∃ Λ', Λ' ⋖ Λ
    · obtain ⟨Λ', h⟩ := h
      obtain ⟨b, hb, he⟩ :=
        Representation.isLocallyIsomorphic_iff.1 (hP.isLocallyIsomorphic_quotient h) p
      exact ⟨b, hb, fun hΛ ↦ by obtain rfl := hΛ.unique_left h; exact he⟩
    · exact ⟨1, p.asIdeal.one_notMem, fun hΛ ↦ (h ⟨_, hΛ⟩).elim⟩
  choose b hb hbe using hq
  let I := Finset.Icc (ϖ • Λ₀) Λ₀
  let s := ∏ Λ ∈ I, a Λ * b Λ
  have hu {Λ} (hΛ : Λ ∈ Set.Icc (ϖ • Λ₀) Λ₀) :
      IsUnit (algebraMap R (Localization.Away s) (a Λ * b Λ)) :=
    isUnit_of_dvd_unit (map_dvd _ <| Finset.dvd_prod_of_mem (fun Λ ↦ a Λ * b Λ) <|
      Finset.mem_Icc.2 hΛ) (IsLocalization.Away.algebraMap_isUnit s)
  simp only [map_mul] at hu
  refine ⟨s, fun h ↦ ?_, fun Λ hΛ ↦ nonempty_equiv_standard (hae Λ) _
    (isUnit_of_mul_isUnit_left (hu hΛ)), fun {Λ' Λ} hΛ hmem ↦ nonempty_equiv_quotient (hbe Λ hΛ) _
      (isUnit_of_mul_isUnit_right (hu (Set.Ioc_subset_Icc_self hmem)))⟩
  obtain ⟨Λ, -, h⟩ := p.isPrime.prod_mem_iff.1 h
  exact p.isPrime.mul_notMem (ha Λ) (hb Λ) h

include hϖ in
/-- The main theorem at a prime of `R` which contains the image of `𝔪`. -/
private theorem exists_iso_standard_of_le {P : PeriodicSystem.{u, w} D R}
    (hP : P.IsLocallyStandard) (p : PrimeSpectrum R)
    (hp : ∀ c ∈ maximalIdeal O, algebraMap O R c ∈ p.asIdeal) :
    ∃ f ∉ p.asIdeal, Nonempty ((P.baseChange (Localization.Away f)).Iso
      (D.standard (Localization.Away f))) := by
  obtain ⟨Λ₀⟩ := (inferInstance : Nonempty D.Lattice)
  obtain ⟨s, hs, h, h'⟩ := exists_notMem_forall_nonempty (ϖ := ϖ) hP p Λ₀
  obtain ⟨f, r, hr, hf⟩ := exists_hom_forall_smul_mem_range hϖ _ Λ₀ h h'
  -- `r` has the image `1` in the residue field of `p`
  have hsp : algebraMap R p.asIdeal.ResidueField s ≠ 0 :=
    Ideal.algebraMap_residueField_eq_zero.not.2 hs
  let φ : Localization.Away s →ₐ[R] p.asIdeal.ResidueField :=
    IsLocalization.Away.liftAlgHom (f := Algebra.ofId R _) s hsp.isUnit
  have hφ : (maximalIdeal O).map (algebraMap O (Localization.Away s)) ≤
      RingHom.ker (φ : Localization.Away s →+* p.asIdeal.ResidueField) := by
    refine Ideal.map_le_iff_le_comap.2 fun c hc ↦ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, IsScalarTower.algebraMap_apply O R, RingHom.coe_coe,
      φ.commutes]
    exact Ideal.algebraMap_residueField_eq_zero.2 (hp c hc)
  have hφr : φ r = 1 := by
    rw [← sub_eq_zero, ← _root_.map_one φ, ← map_sub]
    exact RingHom.mem_ker.1 (hφ hr)
  -- hence `r` becomes a unit in `R[1 / a]` for some `a ∉ p`
  obtain ⟨a, ha, ψ, hψ⟩ := Localization.Away.exists_algHom_isUnit_of_residueField_ne_zero p.asIdeal
    φ (fun _ : Unit ↦ r) fun _ ↦ by simp [hφr]
  refine ⟨a, ha, ?_⟩
  algebraize [ψ.toRingHom]
  have hRS : IsScalarTower R (Localization.Away s) (Localization.Away a) :=
    .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  have : IsScalarTower O (Localization.Away s) (Localization.Away a) := .to₁₃₄ O R _ _
  obtain ⟨e⟩ := nonempty_iso_standard_of_isUnit
    (nonempty_linearEquiv_standard hϖ _ Λ₀ h) f hf (Localization.Away a) (hψ ())
  exact ⟨(P.baseChangeTowerIso (Localization.Away s) (Localization.Away a)).symm.trans e⟩

include hϖ in
/-- **Chains of modules are locally isomorphic to the standard chain.** Let `(B, V, O_B, 𝓛)` be an
EL datum over a henselian discrete valuation ring `O` such that `O_B` has a uniformizer, and let `M`
be a periodic system of modules over an `O`-algebra `R` whose modules and cokernels are locally the
standard ones. Then every prime of `R` has a basic open neighbourhood `D(f)` such that `M` becomes
isomorphic to the standard system over `R[1/f]`. -/
theorem IsLocallyStandard.exists_iso_standard {P : PeriodicSystem.{u, w} D R}
    (hP : P.IsLocallyStandard) (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, Nonempty ((P.baseChange (Localization.Away f)).Iso
      (D.standard (Localization.Away f))) := by
  by_cases hp : ∀ c ∈ maximalIdeal O, algebraMap O R c ∈ p.asIdeal
  · exact exists_iso_standard_of_le hϖ hP p hp
  · push Not at hp
    obtain ⟨c, hc, hcp⟩ := hp
    exact exists_iso_standard_of_notMem hϖ hP p hc hcp

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [HenselianRing O (maximalIdeal O)] in
/-- A periodic system which is locally isomorphic to the standard system is a chain of modules. -/
theorem IsLocallyStandard.of_exists_iso_standard {P : PeriodicSystem.{u, w} D R}
    (h : ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal,
      Nonempty ((P.baseChange (Localization.Away f)).Iso (D.standard (Localization.Away f)))) :
    P.IsLocallyStandard where
  isLocallyIsomorphic_rep Λ := Representation.isLocallyIsomorphic_iff.2 fun p ↦ by
    obtain ⟨f, hf, ⟨e⟩⟩ := h p
    -- `e.equiv Λ` is an equivalence between the extensions of scalars of `P.rep Λ` and
    -- `D.latticeSystem.rep Λ` by definition (`baseChange_rep`).
    exact ⟨f, hf, ⟨(e.equiv Λ).trans (Representation.baseChangeTowerEquiv _).symm⟩⟩
  isLocallyIsomorphic_quotient h' := Representation.isLocallyIsomorphic_iff.2 fun p ↦ by
    obtain ⟨f, hf, ⟨e⟩⟩ := h p
    exact ⟨f, hf, ⟨(P.quotientBaseChangeEquiv _ h'.le).symm.trans <|
      (e.quotientEquiv h'.le).trans <| (D.latticeSystem.quotientBaseChangeEquiv _ h'.le).trans
        (Representation.baseChangeTowerEquiv _).symm⟩⟩

include hϖ in
/-- **The local structure of chains of modules.** A periodic system of modules over `R`
satisfies the local conditions for a chain of modules exactly when it is, locally on `Spec R`,
isomorphic to the standard system. -/
theorem isLocallyStandard_iff {P : PeriodicSystem.{u, w} D R} :
    P.IsLocallyStandard ↔ ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal,
      Nonempty ((P.baseChange (Localization.Away f)).Iso (D.standard (Localization.Away f))) :=
  ⟨fun hP ↦ hP.exists_iso_standard hϖ, .of_exists_iso_standard⟩

end Local

section DivisionAlgebra

variable {R : Type u} [CommRing R] [Algebra O R] [IsDomain O] [IsDiscreteValuationRing O]
  [IsFractionRing O K] [IsAdicComplete (maximalIdeal O) O] [IsDomain B] [FiniteDimensional K B]

/-- **The local structure of chains of modules for a division algebra.** Let `B` be a
finite-dimensional division algebra over the fraction field of a complete discrete valuation ring.
A periodic system of modules over `R` satisfies the local conditions for a chain of modules exactly
when it is, locally on `Spec R`, isomorphic to the standard system. -/
theorem isLocallyStandard_iff_of_isDomain {P : PeriodicSystem.{u, w} D R} :
    P.IsLocallyStandard ↔ ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal,
      Nonempty ((P.baseChange (Localization.Away f)).Iso (D.standard (Localization.Away f))) :=
  let ⟨_, hϖ⟩ := D.isMaximalOrder.exists_isUniformizer
  isLocallyStandard_iff hϖ

end DivisionAlgebra

end PeriodicSystem

/-- **Chains of modules are locally isomorphic to the standard chain.** Let `(B, V, O_B, 𝓛)` be an
EL datum over a henselian discrete valuation ring such that `O_B` has a uniformizer, and let `M` be
a chain of modules of type `𝓛` over `R`. Then every prime of `R` has a basic open neighbourhood
`D(f)` such that `M` becomes isomorphic to the standard chain over `R[1/f]`. -/
theorem ModuleChain.exists_iso_standard {R : Type u} [CommRing R] [Algebra O R] [IsDomain O]
    [IsDiscreteValuationRing O] [IsFractionRing O K] [HenselianRing O (maximalIdeal O)]
    {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ) (M : ModuleChain.{u, w} D R)
    (p : PrimeSpectrum R) : ∃ f ∉ p.asIdeal, Nonempty
      ((M.baseChange (Localization.Away f)).toPeriodicSystem.Iso
        (standard D (Localization.Away f)).toPeriodicSystem) :=
  M.isLocallyStandard.exists_iso_standard hϖ p

end TauCeti.ELDatum
